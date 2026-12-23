import Langlands.Endoscopy.Nonstandard.TripleFamilies
import Langlands.Endoscopy.Weighted.RegularToralCommutingProof
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Weighted.DiagramInnerClassProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Identification of rational centralizers along a nonstandard triple: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Weighted
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof

set_option backward.isDefEq.respectTransparency false

section Split

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

local notation "iT" => p.inclusion.hom.hom

private theorem normalizer_weyl (n : normalizerPoints p.inclusion) :
    ∃ w : p.rootDatum.weylGroup, ∀ χ : characterLattice p.torus,
      w • χ = (normalizingAut p.inclusion n).inv ≫ χ := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have himage := (weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp hmem
  exact ⟨⟨w, hw⟩, fun χ => DFunLike.congr_fun he χ⟩

private theorem equal_of_intertwining {A : Type u} [CommRing A] [Algebra k A]
    {ξ ζ : lieKernel p.torus.toGrp A} (g : Lie.AffinePoints G A)
    (h : ∀ (W : Over (Spec (CommRingCat.of k)))
      (i : W ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))
      (a b : W ⟶ p.torus.toGrp.X), (i ≫ g) * (a ≫ iT) = (b ≫ iT) * (i ≫ g) → a = b)
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ζ) : ξ = ζ := by
  apply Subtype.ext
  have he := congrArg (fun v : Additive (lieKernel G A) => v.toMul.val) hg
  change Lie.constant G g * (ξ.val ≫ iT) * (Lie.constant G g)⁻¹ = ζ.val ≫ iT at he
  exact h _ ((algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k A A)).op)
    ξ.val ζ.val (mul_inv_eq_iff_eq_mul.mp he)

/-- One Weyl element relates the coordinates of all pairs of toral vectors that a
given point conjugates into each other. -/
theorem conj_coord_uniform {A : Type u} [CommRing A] [IsLocalRing A] [Algebra k A]
    (g : Lie.AffinePoints G A) :
    ∃ w : p.rootDatum.weylGroup, ∀ {ξ ζ : lieKernel p.torus.toGrp A},
      adjoint G A g (toralVector p ξ) = toralVector p ζ →
        ∀ χ, StableToralClassProof.coord ξ χ = StableToralClassProof.coord ζ (w • χ) := by
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨n, hn⟩ := Chevalley.cell_intertwining p g
  obtain ⟨w, hw⟩ := normalizer_weyl p n
  refine ⟨w, fun {ξ ζ} hg => ?_⟩
  obtain ⟨zeta, hzeta, ha⟩ := Chevalley.normalizer_action p n w hw (he A ζ)
  have hξ : ξ = zeta := equal_of_intertwining p _ hn
    (by rw [map_mul, Module.End.mul_apply, hg, ha])
  subst hξ
  intro χ
  rw [StableToralClassProof.coord, ← hzeta χ, AlgHom.comp_apply, toralAction_linear, he A ζ]
  rfl

/-- Toral vectors commute. -/
theorem toralVector_lie_toralVector [LocallyOfFiniteType G.X.hom] (ξ ζ : lieKernel p.torus.toGrp k) :
    ⁅toralVector p ξ, toralVector p ζ⁆ = 0 := by
  have hz : toralVector p ζ ∈ weightSpace p.inclusion 0 := by
    rw [← principalGrade_zero_eq_weightSpace p, principalGrade, ite_eq_left rfl]
    exact SubgroupFunctor.mem_range.mpr ⟨ζ.val, rfl⟩
  rw [GeometricLie.toral_bracket G p ξ 0 _ hz, Lie.characterValue_zero]
  exact zero_smul _ _

/-- Toral vectors determine the tangent vectors of the torus. -/
theorem toralVector_injective {A : Type u} [CommRing A] [Algebra k A] :
    Function.Injective (toralVector p (A := A)) := by
  intro ξ ζ h
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  apply Subtype.ext
  have he := congrArg (fun v : Additive (lieKernel G A) => v.toMul.val) h
  change ξ.val ≫ iT = ζ.val ≫ iT at he
  exact (cancel_mono _).mp he

end Split

section BaseChange

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance baseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance baseChangeFiniteType : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

open StableToralClassProof DiagramLieCoverTorus

variable (d : GaloisPinningData F K G)

/-- The Galois conjugate of a toral point, in the pinned action. -/
abbrev galPoint (σ : K ≃ₐ[F] K) (U : ToralPoint (pinningDatum d) K) : ToralPoint (pinningDatum d) K :=
  changePoint (d.galoisAction σ).weightEquiv σ.toAddEquiv.toAddMonoidHom.toIntLinearMap U

omit [LocallyOfFiniteType G.X.hom] in
theorem vec_injective : Function.Injective (vec d) := by
  intro X X' h
  have h' : Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning (tangent d X)) =
      Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning (tangent d X')) := h
  have ht := toralVector_injective d.toSplitPinning
    ((Lie.kernelBaseChangeLinearEquiv F K G K).injective h')
  apply LinearMap.ext
  intro χ
  rw [← coord_tangent d X χ, ← coord_tangent d X' χ, ht]

set_option maxRecDepth 4096 in
theorem vec_lie_vec (U U' : ToralPoint (pinningDatum d) K) : ⁅vec d U, vec d U'⁆ = 0 := by
  change ⁅Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning (tangent d U)),
    Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning (tangent d U'))⁆ = 0
  rw [← Lie.kernelBaseChangeLinearEquiv_lie, toralVector_lie_toralVector, LinearEquiv.map_zero]

omit [LocallyOfFiniteType G.X.hom] in
theorem exists_point (ζ : lieKernel d.toSplitPinning.torus.toGrp K) :
    ∃ U : ToralPoint (pinningDatum d) K, ∀ χ, coord ζ χ = U χ := by
  obtain ⟨e, he, _⟩ := toralTangent K d.toSplitPinning.torus d.isSplitTorus
  refine ⟨((e K ζ).toLinearMap.restrictScalars ℤ).comp (toralLinearMap K _), fun χ => ?_⟩
  rw [coord, ← he K]
  rfl

set_option maxRecDepth 4096 in
/-- A vector commuting with a regular toral vector is toral. -/
theorem toral_of_lie {X : ToralPoint (pinningDatum d) K} (hX : ToralRegular X)
    {W : Additive (lieKernel G K)} (hW : ⁅vec d X, W⁆ = 0) :
    ∃ U, W = vec d U := by
  have hs : ⁅toralVector d.toSplitPinning (tangent d X),
      (Lie.kernelBaseChangeLinearEquiv F K G K).symm W⁆ = 0 := by
    apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
    rw [Lie.kernelBaseChangeLinearEquiv_lie, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero]
    exact hW
  obtain ⟨ζ, hζ⟩ := RegularToralCommutingProof.toral_of_lie_eq_zero d.toSplitPinning
    (fun i => (coord_tangent d X _).trans_ne (hX i)) hs
  obtain ⟨U, hU⟩ := exists_point d ζ
  exact ⟨U, by rw [vec_eq d hU, ← hζ, LinearEquiv.apply_symm_apply]⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- One Weyl element describes the action of a point on all toral vectors it keeps toral. -/
theorem weyl_uniform (m : Lie.AffinePoints G K) :
    ∃ a ∈ leviWeyl (pinningDatum d) Set.univ, ∀ U U' : ToralPoint (pinningDatum d) K,
      adjoint G K m (vec d U) = vec d U' → U' = weylPoint a U := by
  obtain ⟨w, hw⟩ := conj_coord_uniform d.toSplitPinning
    ((Lie.affineBaseChangeEquiv F K G K).symm m)
  refine ⟨RootPairing.Equiv.weightHom _ w.val, weightHom_mem_leviWeyl d w, fun U U' h => ?_⟩
  have h' := hw (adjoint_transfer (u := toralVector d.toSplitPinning (tangent d U))
    (v := toralVector d.toSplitPinning (tangent d U')) h)
  apply LinearMap.ext
  intro χ
  symm
  change U ((RootPairing.Equiv.weightHom _ w.val).symm χ) = U' χ
  rw [← coord_tangent d U, h', ← coord_tangent d U']
  congr 1
  exact LinearEquiv.apply_symm_apply _ _

theorem galois_vec (σ : K ≃ₐ[F] K) (U : ToralPoint (pinningDatum d) K) :
    lieKernelMapLinear G σ.toAlgHom (vec d U) = vec d (galPoint d σ U) := by
  rw [vec_eq d (coord_galoisTwist_point d σ (coord_tangent d U))]
  exact galoisTwist_vector d σ (tangent d U)

theorem fixed_iff (σ : K ≃ₐ[F] K) (g : Lie.AffinePoints G K) (U : ToralPoint (pinningDatum d) K) :
    lieKernelMapLinear G σ.toAlgHom (adjoint G K g⁻¹ (vec d U)) = adjoint G K g⁻¹ (vec d U) ↔
      adjoint G K (Lie.affineMap G σ.toAlgHom g * g⁻¹) (vec d U) = vec d (galPoint d σ U) := by
  rw [adjoint_naturality, galois_vec, map_inv, adjoint_mul_apply]
  constructor
  · intro h
    rw [← h, ← adjoint_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
  · intro h
    rw [← h, adjoint_inv_apply]

set_option maxRecDepth 4096 in
/-- A point carrying a regular toral vector to a toral vector acts on all toral vectors
through a single Weyl element. -/
theorem weyl_action {X X' : ToralPoint (pinningDatum d) K} (hX : ToralRegular X)
    (m : Lie.AffinePoints G K) (hm : adjoint G K m (vec d X) = vec d X') :
    ∃ a ∈ leviWeyl (pinningDatum d) Set.univ, X' = weylPoint a X ∧
      ∀ U, adjoint G K m (vec d U) = vec d (weylPoint a U) := by
  obtain ⟨a, ha, hu⟩ := weyl_uniform d m
  have hX' : X' = weylPoint a X := hu X X' hm
  refine ⟨a, ha, hX', fun U => ?_⟩
  have hreg : ToralRegular X' := hX' ▸ DiagramInnerClassProof.toralRegular_weylPoint ha hX
  have hl : ⁅vec d X', adjoint G K m (vec d U)⁆ = 0 := by
    rw [← hm, ← Lie.adjoint_lie K m, vec_lie_vec, LinearMap.map_zero]
  obtain ⟨U', hU'⟩ := toral_of_lie d hreg hl
  rw [hU', ← hu U U' hU']

set_option maxRecDepth 4096 in
/-- A rational vector commuting with a rational vector that a point moves to a regular
toral vector is moved to a toral vector as well. -/
theorem toral_of_commute {X : ToralPoint (pinningDatum d) K} (hX : ToralRegular X)
    {g : Lie.AffinePoints G K} {Y V : Additive (lieKernel G F)}
    (hg : adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) = vec d X)
    (hV : ⁅Y, V⁆ = 0) :
    ∃ U, adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V) = vec d U := by
  apply toral_of_lie d hX
  rw [← hg, ← Lie.adjoint_lie K g, ← Lie.lieKernelMapLinear_lie, hV, LinearMap.map_zero,
    LinearMap.map_zero]

/-- A toral vector whose conjugate by `g⁻¹` is Galois fixed is the conjugate of a rational
vector. -/
theorem exists_rational [IsGalois F K] (g : Lie.AffinePoints G K)
    {U : ToralPoint (pinningDatum d) K}
    (hU : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear G σ.toAlgHom (adjoint G K g⁻¹ (vec d U)) =
      adjoint G K g⁻¹ (vec d U)) :
    ∃ W, adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) W) = vec d U := by
  obtain ⟨W, hW⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K G
    (⟨adjoint G K g⁻¹ (vec d U), hU⟩ : Lie.coefficientFixedLie F K G)
  refine ⟨W, ?_⟩
  rw [hW]
  have := adjoint_inv_apply g⁻¹ (vec d U)
  rw [inv_inv] at this
  exact this

end BaseChange

section Triple

variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] {A B : DiagramPinned F K}

open StableToralClassProof DiagramLieCoverTorus

private theorem lieMap_regular (T : LeviTriple A B) {X : ToralPoint A.datum K}
    (hX : ToralRegular X) : ToralRegular (T.lieMap X) := by
  obtain ⟨τ, hτ⟩ := exists_matching_lines T.j
  intro j h0
  exact hX (τ j) ((toralTransport_zero_iff _ X (hτ j)).mpr h0)

/-- The toral transport of a triple commutes with the Galois actions on the pinned tori. -/
theorem lieMap_galois (T : LeviTriple A B) (σ : K ≃ₐ[F] K) (U : ToralPoint A.datum K) :
    T.lieMap (galPoint A.pin σ U) = galPoint B.pin σ (T.lieMap U) := by
  simp only [galPoint, changePoint, LeviTriple.lieMap]
  rw [toralTransport_postcomp (DiagramCartanProof.toralUnits T.j K)
      (DiagramCartanProof.toralUnits T.j K),
    DiagramCartanProof.transport_weylPoint _ U (T.galois σ).2.2.1]

/-- Every Weyl element of the first datum has a partner in the second datum, compatible with
the toral transport. -/
theorem lieMap_weyl (T : LeviTriple A B) {a : A.datum.X ≃ₗ[ℤ] A.datum.X}
    (ha : a ∈ leviWeyl A.datum Set.univ) :
    ∃ b ∈ leviWeyl B.datum Set.univ, ∀ U : ToralPoint A.datum K,
      T.lieMap (weylPoint a U) = weylPoint b (T.lieMap U) := by
  obtain ⟨τ, hτ⟩ := exists_matching_lines T.j
  obtain ⟨b, hb, hab⟩ := DiagramCartanProof.partner_first τ hτ a ha
  exact ⟨b, hb, fun U => DiagramCartanProof.transport_weylPoint _ U hab⟩

/-- The Weyl group acts freely on regular toral points. -/
theorem weyl_eq_of_regular {D : BasedDatum.{0,0,0}} {b b' : D.X ≃ₗ[ℤ] D.X}
    (hb : b ∈ leviWeyl D Set.univ) (hb' : b' ∈ leviWeyl D Set.univ) {Q : ToralPoint D K}
    (hQ : ToralRegular Q) (h : weylPoint b Q = weylPoint b' Q) : b = b' := by
  have : Finite D.datum.weylGroup := Langlands.Ngo.finite_weylGroup D.datum
  have hW : IsUnit (Nat.card D.datum.weylGroup : K) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have h1 : b'⁻¹ * b = 1 := toralRegular_free Q hQ hW (S := Set.univ) (b'⁻¹ * b)
    (mul_mem (inv_mem hb') hb) (fun x => by
      have hx := LinearMap.congr_fun h (b x)
      change Q (b.symm (b x)) = Q (b'.symm (b x)) at hx
      change Q (b'.symm (b x)) = Q x
      rw [LinearEquiv.symm_apply_apply] at hx
      exact hx.symm)
  exact (inv_mul_eq_one.mp h1).symm

omit [CharZero K] in
theorem atTorus_inv {D : DiagramPinned F K} {g : Lie.AffinePoints D.group K} {V : D.lie}
    {U : ToralPoint D.datum K} (h : AtTorus D g V U) :
    adjoint D.group K g⁻¹ (vec D.pin U) = lieKernelMapLinear D.group (Algebra.ofId F K) V := by
  have h' : adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) V) =
    vec D.pin U := h
  rw [← h', adjoint_inv_apply]

/-- For conjugators of corresponding regular points to the pinned tori, a toral vector of
the first torus comes from a Galois-fixed vector exactly when the corresponding toral
vector of the second torus does. -/
theorem fixed_iff_fixed (T : LeviTriple A B) {X : ToralPoint A.datum K} (hX : ToralRegular X)
    {Y : A.lie} {Z : B.lie} {g : Lie.AffinePoints A.group K} {h : Lie.AffinePoints B.group K}
    (hg : AtTorus A g Y X) (hh : AtTorus B h Z (T.lieMap X)) (σ : K ≃ₐ[F] K)
    (U : ToralPoint A.datum K) :
    lieKernelMapLinear A.group σ.toAlgHom (adjoint A.group K g⁻¹ (vec A.pin U)) =
        adjoint A.group K g⁻¹ (vec A.pin U) ↔
      lieKernelMapLinear B.group σ.toAlgHom (adjoint B.group K h⁻¹ (vec B.pin (T.lieMap U))) =
        adjoint B.group K h⁻¹ (vec B.pin (T.lieMap U)) := by
  have hXB := lieMap_regular T hX
  obtain ⟨a, ha, hXa, hUa⟩ := weyl_action A.pin hX _ ((fixed_iff A.pin σ g X).mp (by
    rw [atTorus_inv hg]
    exact Lie.lieKernelMapLinear_base_fixed F K A.group Y σ))
  obtain ⟨b, hb, hXb, hUb⟩ := weyl_action B.pin hXB _ ((fixed_iff B.pin σ h _).mp (by
    rw [atTorus_inv hh]
    exact Lie.lieKernelMapLinear_base_fixed F K B.group Z σ))
  obtain ⟨b', hb', hab⟩ := lieMap_weyl T ha
  have hbb : b = b' := weyl_eq_of_regular hb hb' hXB (by
    rw [← hXb, ← hab, ← hXa, lieMap_galois])
  subst hbb
  rw [fixed_iff, fixed_iff, hUa, hUb, (vec_injective A.pin).eq_iff,
    (vec_injective B.pin).eq_iff, ← hab, ← lieMap_galois, T.lieMap.injective.eq_iff]

section Directions

variable {D : DiagramPinned F K} {g : Lie.AffinePoints D.group K}

omit [CharZero K] in
theorem atTorus_unique {V : D.lie} {U U' : ToralPoint D.datum K} (h : AtTorus D g V U)
    (h' : AtTorus D g V U') : U = U' :=
  vec_injective D.pin (Eq.trans (Eq.symm h) h')

omit [CharZero K] in
theorem rational_unique {V V' : D.lie} {U : ToralPoint D.datum K} (h : AtTorus D g V U)
    (h' : AtTorus D g V' U) : V = V' := by
  apply Lie.lieKernelMapLinear_base_injective F K D.group
  rw [← atTorus_inv h, ← atTorus_inv h']

omit [CharZero K] in
set_option maxRecDepth 4096 in
/-- Rational vectors that one point moves into the pinned torus commute. -/
theorem mem_centralizer {Z W : D.lie} {U₀ U : ToralPoint D.datum K} (h₀ : AtTorus D g Z U₀)
    (h : AtTorus D g W U) : W ∈ centralizerLie D Z := by
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply]
  apply Lie.lieKernelMapLinear_base_injective F K D.group
  rw [Lie.lieKernelMapLinear_lie, ← atTorus_inv h₀, ← atTorus_inv h,
    ← Lie.adjoint_lie K g⁻¹, vec_lie_vec, LinearMap.map_zero, LinearMap.map_zero]

omit [CharZero K] in
theorem atTorus_add {V V' : D.lie} {U U' : ToralPoint D.datum K} (h : AtTorus D g V U)
    (h' : AtTorus D g V' U') : AtTorus D g (V + V') (U + U') := by
  have e : adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) V) =
    vec D.pin U := h
  have e' : adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) V') =
    vec D.pin U' := h'
  show adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) (V + V')) =
    vec D.pin (U + U')
  rw [LinearMap.map_add, LinearMap.map_add, e, e', LinearMap.map_add]

omit [CharZero K] in
set_option synthInstance.maxHeartbeats 200000 in
theorem atTorus_smul {V : D.lie} {U : ToralPoint D.datum K} (h : AtTorus D g V U) (c : F) :
    AtTorus D g (c • V) ((Algebra.ofId F K).toRingHom c • U) := by
  have e : adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) V) =
    vec D.pin U := h
  show adjoint D.group K g (lieKernelMapLinear D.group (Algebra.ofId F K) (c • V)) =
    vec D.pin ((Algebra.ofId F K).toRingHom c • U)
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smul, e, LinearMap.map_smul]

omit [CharZero K] in
set_option maxRecDepth 4096 in
/-- A centralizer direction of a rational vector moved to a regular toral vector is moved
into the pinned torus as well. -/
theorem exists_toral {X : ToralPoint D.datum K} (hX : ToralRegular X) {Y V : D.lie}
    (hg : AtTorus D g Y X) (hV : V ∈ centralizerLie D Y) : ∃ U, AtTorus D g V U := by
  have hl := LinearMap.mem_ker.mp hV
  rw [LieModule.toEnd_apply_apply] at hl
  exact toral_of_commute D.pin hX hg hl

end Directions

section Partners

variable [CharZero F] [IsAlgClosure F K] (T : LeviTriple A B) {X : ToralPoint A.datum K}
  (hX : ToralRegular X) {Y : A.lie} {Z : B.lie} {g : Lie.AffinePoints A.group K}
  {h : Lie.AffinePoints B.group K} (hg : AtTorus A g Y X) (hh : AtTorus B h Z (T.lieMap X))
include hX hg hh

/-- A rational vector moved to a toral vector `U` has a partner moved to `T.lieMap U`. -/
theorem exists_partner {V : A.lie} {U : ToralPoint A.datum K} (hV : AtTorus A g V U) :
    ∃ W : B.lie, AtTorus B h W (T.lieMap U) := by
  have : IsGalois F K := IsAlgClosure.isGalois F K
  exact exists_rational B.pin h fun σ => (fixed_iff_fixed T hX hg hh σ U).mp (by
    rw [atTorus_inv hV]
    exact Lie.lieKernelMapLinear_base_fixed F K A.group V σ)

/-- A rational vector moved to `T.lieMap U` has a partner moved to `U`. -/
theorem exists_partner_symm {W : B.lie} {U : ToralPoint A.datum K}
    (hW : AtTorus B h W (T.lieMap U)) : ∃ V : A.lie, AtTorus A g V U := by
  have : IsGalois F K := IsAlgClosure.isGalois F K
  exact exists_rational A.pin g fun σ => (fixed_iff_fixed T hX hg hh σ U).mpr (by
    rw [atTorus_inv hW]
    exact Lie.lieKernelMapLinear_base_fixed F K B.group W σ)

set_option synthInstance.maxHeartbeats 200000 in
/-- The identification of rational centralizers along a Levi triple. -/
theorem exists_identification :
    ∃ e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z,
      (∀ V : centralizerLie A Y, ∃ U, AtTorus A g V.val U) ∧
      ∀ (V : centralizerLie A Y) (U : ToralPoint A.datum K),
        AtTorus A g V.val U ↔ AtTorus B h (e V).val (T.lieMap U) := by
  have hXB := lieMap_regular T hX
  choose P hP using fun V : centralizerLie A Y => exists_toral hX hg V.2
  choose Q hQ using fun V : centralizerLie A Y => exists_partner T hX hg hh (hP V)
  have hmem : ∀ V, Q V ∈ centralizerLie B Z := fun V => mem_centralizer hh (hQ V)
  let e₀ : centralizerLie A Y →ₗ[F] centralizerLie B Z :=
    { toFun := fun V => ⟨Q V, hmem V⟩
      map_add' := fun V V' => by
        apply Subtype.ext
        show Q (V + V') = Q V + Q V'
        apply rational_unique (hQ (V + V'))
        rw [atTorus_unique (hP (V + V')) (atTorus_add (hP V) (hP V')), LinearEquiv.map_add]
        exact atTorus_add (hQ V) (hQ V')
      map_smul' := fun c V => by
        apply Subtype.ext
        show Q (c • V) = c • Q V
        apply rational_unique (hQ (c • V))
        rw [atTorus_unique (hP (c • V)) (atTorus_smul (hP V) c), LinearEquiv.map_smul]
        exact atTorus_smul (hQ V) c }
  have hinj : Function.Injective e₀ := by
    intro V V' hV
    have hQV : Q V = Q V' := congrArg Subtype.val hV
    have h1 : AtTorus B h (Q V) (T.lieMap (P V')) := by
      rw [hQV]
      exact hQ V'
    have h2 : P V = P V' := T.lieMap.injective (atTorus_unique (hQ V) h1)
    have h3 : AtTorus A g V'.val (P V) := by
      rw [h2]
      exact hP V'
    exact Subtype.ext (rational_unique (hP V) h3)
  have hsurj : Function.Surjective e₀ := by
    intro W
    obtain ⟨U', hU'⟩ := exists_toral hXB hh W.2
    have hU : AtTorus B h W.val (T.lieMap (T.lieMap.symm U')) := by
      rw [LinearEquiv.apply_symm_apply]
      exact hU'
    obtain ⟨V₀, hV₀⟩ := exists_partner_symm T hX hg hh hU
    have hV₀mem : V₀ ∈ centralizerLie A Y := mem_centralizer hg hV₀
    refine ⟨⟨V₀, hV₀mem⟩, Subtype.ext ?_⟩
    show Q ⟨V₀, hV₀mem⟩ = W.val
    apply rational_unique (hQ ⟨V₀, hV₀mem⟩)
    rw [atTorus_unique (hP ⟨V₀, hV₀mem⟩) hV₀]
    exact hU
  refine ⟨LinearEquiv.ofBijective e₀ ⟨hinj, hsurj⟩, fun V => ⟨P V, hP V⟩, fun V U => ?_⟩
  rw [LinearEquiv.ofBijective_apply]
  change AtTorus A g V.val U ↔ AtTorus B h (Q V) (T.lieMap U)
  constructor
  · intro hU
    rw [← atTorus_unique (hP V) hU]
    exact hQ V
  · intro hU
    rw [← T.lieMap.injective (atTorus_unique (hQ V) hU)]
    exact hP V

end Partners

end Triple

end Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof

namespace Langlands.Endoscopy.Nonstandard

/-- The identification of rational centralizers along a Levi triple
(`IdentifiedCentralizersStatement`). -/
theorem identifiedCentralizers : IdentifiedCentralizersStatement := by
  intro F K _ _ _ _ _ _ A B T X hX Y Z g h hg hh
  exact IdentifiedCentralizersProof.exists_identification T hX hg hh

end Langlands.Endoscopy.Nonstandard

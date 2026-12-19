import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbit
import Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof
import Langlands.Ngo.ChevalleyConjugacy
import Langlands.Ngo.ChevalleyTorus
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Lie.FieldExtension

/-! # Rational Lie elements in a geometric toral class: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Endoscopy.LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.Weighted.StableToralClassProof

set_option backward.isDefEq.respectTransparency false

section Split

variable {k : Type u} [Field k]

/-- The coordinates of a torus tangent vector: the `ε`-coefficients of all character values. -/
def coord {T : CommGroupScheme (Spec (CommRingCat.of k))} {A : Type u} [CommRing A]
    [Algebra k A] (ξ : lieKernel T.toGrp A) (χ : characterLattice T) : A :=
  (Lie.characterValue χ ξ.val : DualNumber A).snd

theorem coord_injective {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) {A : Type u} [CommRing A] [Algebra k A]
    {ξ ζ : lieKernel T.toGrp A} (h : ∀ χ, coord ξ χ = coord ζ χ) : ξ = ζ := by
  obtain ⟨e, he, _⟩ := toralTangent k T hT
  apply (e A).injective
  exact toralAlgHom_ext k fun χ => (he A ξ χ).trans ((h χ).trans (he A ζ χ).symm)

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)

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

/-- Conjugate toral vectors over a local ring differ by a Weyl element; no regularity is
needed. -/
theorem conj_coord {A : Type u} [CommRing A] [IsLocalRing A] [Algebra k A]
    (g : Lie.AffinePoints G A) {ξ ζ : lieKernel p.torus.toGrp A}
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ζ) :
    ∃ w : p.rootDatum.weylGroup, ∀ χ, coord ξ χ = coord ζ (w • χ) := by
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨n, hn⟩ := Chevalley.cell_intertwining p g
  obtain ⟨w, hw⟩ := normalizer_weyl p n
  obtain ⟨zeta, hzeta, ha⟩ := Chevalley.normalizer_action p n w hw (he A ζ)
  have hξ : ξ = zeta := equal_of_intertwining p _ hn
    (by rw [map_mul, Module.End.mul_apply, hg, ha])
  subst hξ
  refine ⟨w, fun χ => ?_⟩
  rw [coord, ← hzeta χ, AlgHom.comp_apply, toralAction_linear, he A ζ]
  rfl

/-- Every Weyl element is realized by a conjugation on toral vectors. -/
theorem weyl_coord {A : Type u} [CommRing A] [Algebra k A] (w : p.rootDatum.weylGroup)
    (ξ : lieKernel p.torus.toGrp A) :
    ∃ (g : Lie.AffinePoints G A) (ζ : lieKernel p.torus.toGrp A),
      (∀ χ, coord ζ χ = coord ξ (w • χ)) ∧
        adjoint G A g (toralVector p ξ) = toralVector p ζ := by
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨g, ζ, hζ, ha⟩ := Chevalley.weyl_action p w (he A ξ)
  refine ⟨g, ζ, fun χ => ?_, ha⟩
  rw [coord, ← hζ χ, AlgHom.comp_apply, toralAction_linear, he A ξ]
  rfl

theorem adjoint_mul_apply {A : Type u} [CommRing A] [Algebra k A] (g h : Lie.AffinePoints G A)
    (x : Additive (lieKernel G A)) : adjoint G A (g * h) x = adjoint G A g (adjoint G A h x) := by
  rw [map_mul, Module.End.mul_apply]

theorem adjoint_inv_apply {A : Type u} [CommRing A] [Algebra k A] (g : Lie.AffinePoints G A)
    (x : Additive (lieKernel G A)) : adjoint G A g⁻¹ (adjoint G A g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end Split

section BaseChange

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance baseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

theorem adjoint_transfer {g : Lie.AffinePoints G K} {u v : Additive (lieKernel G_K K)}
    (h : adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K u) =
      Lie.kernelBaseChangeLinearEquiv F K G K v) :
    adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm g) u = v := by
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply, h]

theorem mem_iff (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K)
    (Y : Additive (lieKernel G F)) :
    Y ∈ stableToralClass d X ↔ ∃ t : lieKernel d.toSplitPinning.torus.toGrp K,
      (∀ χ, coord t χ = X χ) ∧ ∃ g : Lie.AffinePoints G K,
        adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) =
          Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t) :=
  Iff.rfl

/-- Membership in the class of a fixed member is geometric conjugacy to that member. -/
theorem mem_iff_conjugate (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K)
    {Y₀ : Additive (lieKernel G F)} (h₀ : Y₀ ∈ stableToralClass d X)
    (Y : Additive (lieKernel G F)) :
    Y ∈ stableToralClass d X ↔ LieConjugateOver K Y₀ Y := by
  obtain ⟨t₀, ht₀, g₀, hg₀⟩ := (mem_iff d X Y₀).mp h₀
  constructor
  · intro h
    obtain ⟨t, ht, g, hg⟩ := (mem_iff d X Y).mp h
    have htt : t = t₀ := coord_injective d.isSplitTorus fun χ => (ht χ).trans (ht₀ χ).symm
    subst htt
    refine ⟨g⁻¹ * g₀, ?_⟩
    rw [adjoint_mul_apply, hg₀, ← hg, adjoint_inv_apply]
  · rintro ⟨h, hh⟩
    refine (mem_iff d X Y).mpr ⟨t₀, ht₀, g₀ * h⁻¹, ?_⟩
    rw [adjoint_mul_apply, ← hh, adjoint_inv_apply, hg₀]

/-- Two classes sharing a rational member have Weyl-conjugate toral points. -/
theorem orbit_eq_of_mem (d : GaloisPinningData F K G) {X X' : ToralPoint (pinningDatum d) K}
    {Y : Additive (lieKernel G F)} (h : Y ∈ stableToralClass d X)
    (h' : Y ∈ stableToralClass d X') :
    toralOrbit Set.univ X = toralOrbit Set.univ X' := by
  obtain ⟨t, ht, g, hg⟩ := (mem_iff d X Y).mp h
  obtain ⟨t', ht', g', hg'⟩ := (mem_iff d X' Y).mp h'
  have hc : adjoint G K (g' * g⁻¹)
      (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t)) =
      Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t') := by
    rw [adjoint_mul_apply, ← hg, adjoint_inv_apply, hg']
  obtain ⟨w, hw⟩ := conj_coord d.toSplitPinning _ (adjoint_transfer hc)
  rw [toralOrbit_eq_iff]
  refine ⟨RootPairing.Equiv.weightHom _ w.val, ?_, ?_⟩
  · rw [leviWeyl_univ]
    exact ⟨w, rfl⟩
  · apply LinearMap.ext
    intro χ
    change X ((RootPairing.Equiv.weightHom _ w.val).symm χ) = X' χ
    rw [← ht, hw, ← ht']
    congr 1
    exact LinearEquiv.apply_symm_apply _ _

/-- A rational member of a class lies in the class of every Weyl translate. -/
theorem mem_of_orbit_eq (d : GaloisPinningData F K G) {X X' : ToralPoint (pinningDatum d) K}
    {Y : Additive (lieKernel G F)} (h : Y ∈ stableToralClass d X)
    (ho : toralOrbit Set.univ X = toralOrbit Set.univ X') :
    Y ∈ stableToralClass d X' := by
  obtain ⟨t, ht, g, hg⟩ := (mem_iff d X Y).mp h
  obtain ⟨v, hv, rfl⟩ := toralOrbit_eq_iff.mp ho
  rw [leviWeyl_univ] at hv
  obtain ⟨w, rfl⟩ := hv
  obtain ⟨h, ζ, hζ, ha⟩ := weyl_coord d.toSplitPinning w⁻¹ t
  refine (mem_iff d _ Y).mpr ⟨ζ, fun χ => ?_, Lie.affineBaseChangeEquiv F K G K h * g, ?_⟩
  · rw [hζ, ht]
    rfl
  · rw [adjoint_mul_apply, hg, ← Lie.kernelBaseChangeLinearEquiv_adjoint, ha]

theorem weightHom_mem_leviWeyl (d : GaloisPinningData F K G)
    (w : d.toSplitPinning.rootDatum.weylGroup) :
    RootPairing.Equiv.weightHom (pinningDatum d).datum w.val ∈
      leviWeyl (pinningDatum d) Set.univ := by
  rw [leviWeyl_univ]
  exact ⟨w, rfl⟩

/-- The Galois twist of a tangent vector of the base-changed torus. -/
def galoisTwist (d : GaloisPinningData F K G) (σ : K ≃ₐ[F] K)
    (t : lieKernel d.toSplitPinning.torus.toGrp K) : lieKernel d.toSplitPinning.torus.toGrp K :=
  (Lie.kernelBaseChangeEquiv F K d.torus.toGrp K).symm
    (lieKernelMap d.torus.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K d.torus.toGrp K t))

theorem galoisTwist_vector (d : GaloisPinningData F K G) (σ : K ≃ₐ[F] K)
    (t : lieKernel d.toSplitPinning.torus.toGrp K) :
    lieKernelMapLinear G σ.toAlgHom
        (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t)) =
      Lie.kernelBaseChangeLinearEquiv F K G K
        (toralVector d.toSplitPinning (galoisTwist d σ t)) := by
  apply Additive.toMul.injective
  change lieKernelMap G σ.toAlgHom (Lie.kernelBaseChangeEquiv F K G K
      (Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion) K t)) =
    Lie.kernelBaseChangeEquiv F K G K
      (Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion) K
        (galoisTwist d σ t))
  rw [Lie.kernelBaseChangeEquiv_target, Lie.kernelBaseChangeEquiv_target, galoisTwist,
    MulEquiv.apply_symm_apply, lieKernelMap_target]

/-- The dual-number extension of `σ`, as a `K`-algebra map into the twisted test algebra. -/
def galoisDualMap (σ : K ≃ₐ[F] K) :
    DualNumber K →ₐ[K] Lie.GaloisTestAlgebra σ (DualNumber K) :=
  { (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.toAlgHom).toRingHom with
    commutes' := fun _ => TrivSqZeroExt.ext rfl (map_zero σ) }

theorem coord_galoisTwist (d : GaloisPinningData F K G) (σ : K ≃ₐ[F] K)
    (t : lieKernel d.toSplitPinning.torus.toGrp K) (χ : characterLattice d.toSplitPinning.torus) :
    coord (galoisTwist d σ t) (characterLattice.galoisRepresentation F K d.torus σ χ) =
      σ (coord t χ) := by
  have key : Lie.galoisTestPoint F K σ (DualNumber K) d.torus.toGrp (galoisTwist d σ t).val =
      Lie.affineMap _ (galoisDualMap σ) t.val := by
    apply (Lie.affineBaseChangeEquiv F K d.torus.toGrp
      (Lie.GaloisTestAlgebra σ (DualNumber K))).injective
    refine (Lie.affineBaseChangeEquiv_galoisTestPoint F K σ (DualNumber K) d.torus.toGrp
      _).trans (Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality F K d.torus.toGrp
        (galoisDualMap σ) t.val).symm)
    exact congrArg Subtype.val ((Lie.kernelBaseChangeEquiv F K d.torus.toGrp K).apply_symm_apply
      (lieKernelMap d.torus.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K d.torus.toGrp K t)))
  unfold coord
  have hv := CocharacterDatum.characterValue_affineMap (Z := d.toSplitPinning.torus) χ
    (galoisDualMap σ) t.val
  rw [Lie.characterValue_galoisRepresentation F K σ (DualNumber K) d.torus χ, key]
  erw [hv, Units.coe_map]
  rfl

/-- The coordinates of the Galois twist are the Galois conjugate of the toral point. -/
theorem coord_galoisTwist_point (d : GaloisPinningData F K G) [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[F] K) {X : ToralPoint (pinningDatum d) K}
    {t : lieKernel d.toSplitPinning.torus.toGrp K} (ht : ∀ χ, coord t χ = X χ)
    (χ : characterLattice d.toSplitPinning.torus) :
    coord (galoisTwist d σ t) χ = changePoint (d.galoisAction σ).weightEquiv
      σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X χ := by
  have hχ : χ = characterLattice.galoisRepresentation F K d.torus σ
      ((d.galoisAction σ).weightEquiv.symm χ) :=
    ((d.galoisAction σ).weightEquiv.apply_symm_apply χ).symm
  rw [hχ, coord_galoisTwist, ht, ← hχ]
  rfl

/-- The Galois conjugate of a rational member's toral point gives a class containing it. -/
theorem mem_galois (d : GaloisPinningData F K G) [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[F] K) {X : ToralPoint (pinningDatum d) K} {Y : Additive (lieKernel G F)}
    (h : Y ∈ stableToralClass d X) :
    Y ∈ stableToralClass d (changePoint (d.galoisAction σ).weightEquiv
      σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X) := by
  obtain ⟨t, ht, g, hg⟩ := (mem_iff d X Y).mp h
  refine (mem_iff d _ Y).mpr ⟨galoisTwist d σ t, coord_galoisTwist_point d σ ht,
    Lie.affineMap G σ.toAlgHom g, ?_⟩
  rw [← galoisTwist_vector, ← hg, adjoint_naturality, ← Lie.kernelCoefficientMap_comp]
  have hσ : σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K :=
    AlgHom.ext fun x => σ.commutes x
  rw [hσ]

/-- The star action and the Galois action on toral points give the same Weyl orbit. -/
theorem orbit_star (d : GaloisPinningData F K G) [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[F] K) (X : ToralPoint (pinningDatum d) K) :
    toralOrbit Set.univ (changePoint (pinningStar d σ).val.weightEquiv
      σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X) =
    toralOrbit Set.univ (changePoint (d.galoisAction σ).weightEquiv
      σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X) := by
  obtain ⟨w, hw⟩ := d.exists_weyl_mul_galoisAction_eq_starAction σ
  have hc : changePoint (pinningStar d σ).val.weightEquiv
      σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X =
      weylPoint (RootPairing.Equiv.weightHom (pinningDatum d).datum w.val)
        (changePoint (d.galoisAction σ).weightEquiv
          σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X) := by
    change changePoint (d.starAction σ).val.weightEquiv _ X = _
    have hm : (w.val * d.galoisAction σ).weightEquiv =
        RootPairing.Equiv.weightHom (pinningDatum d).datum w.val *
          RootPairing.Equiv.weightHom (pinningDatum d).datum (d.galoisAction σ) :=
      map_mul (RootPairing.Equiv.weightHom (pinningDatum d).datum) _ _
    rw [← hw, hm]
    rfl
  rw [hc]
  exact (toralOrbit_eq_iff.mpr ⟨_, weightHom_mem_leviWeyl d w, rfl⟩).symm

/-- A class with a rational member is fixed by the star action. -/
theorem fixed_of_mem (d : GaloisPinningData F K G) [LocallyOfFiniteType G.X.hom]
    {X : ToralPoint (pinningDatum d) K} {Y : Additive (lieKernel G F)}
    (h : Y ∈ stableToralClass d X) : IsFixedToralClass d X := by
  intro σ X' hX'
  have h' : Y ∈ stableToralClass d X' := mem_of_orbit_eq d h hX'.symm
  rw [orbit_star]
  exact (orbit_eq_of_mem d h' (mem_galois d σ h')).symm.trans hX'

/-- Every toral point is the coordinate vector of a tangent vector of the split torus. -/
theorem exists_coord (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K) :
    ∃ t : lieKernel d.toSplitPinning.torus.toGrp K, ∀ χ, coord t χ = X χ := by
  obtain ⟨e, he, _⟩ := toralTangent K d.toSplitPinning.torus d.isSplitTorus
  refine ⟨(e K).symm (SymmetricAlgebra.lift (X.liftBaseChange K)), fun χ => ?_⟩
  rw [coord, ← he K, Equiv.apply_symm_apply, toralLinear, SymmetricAlgebra.lift_ι_apply]
  exact (LinearMap.liftBaseChange_tmul (A := K) (l := X) (1 : K) χ).trans (one_smul K (X χ))

/-- Toral vectors whose coordinates lie in one Weyl orbit are conjugate. -/
theorem conj_of_orbit_eq (d : GaloisPinningData F K G) {X X' : ToralPoint (pinningDatum d) K}
    (ho : toralOrbit Set.univ X = toralOrbit Set.univ X')
    {t t' : lieKernel d.toSplitPinning.torus.toGrp K} (ht : ∀ χ, coord t χ = X χ)
    (ht' : ∀ χ, coord t' χ = X' χ) :
    ∃ g : Lie.AffinePoints G K,
      adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t)) =
        Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t') := by
  obtain ⟨v, hv, rfl⟩ := toralOrbit_eq_iff.mp ho
  rw [leviWeyl_univ] at hv
  obtain ⟨w, rfl⟩ := hv
  obtain ⟨h, ζ, hζ, ha⟩ := weyl_coord d.toSplitPinning w⁻¹ t
  have hζt : ζ = t' := coord_injective d.isSplitTorus fun χ => by
    rw [hζ, ht, ht']
    rfl
  subst hζt
  exact ⟨Lie.affineBaseChangeEquiv F K G K h,
    by rw [← Lie.kernelBaseChangeLinearEquiv_adjoint, ha]⟩

/-- For a fixed class, every Galois conjugate of a toral vector is conjugate back to it. -/
theorem galois_conj_of_fixed (d : GaloisPinningData F K G) [LocallyOfFiniteType G.X.hom]
    {X : ToralPoint (pinningDatum d) K} (hX : IsFixedToralClass d X)
    {t : lieKernel d.toSplitPinning.torus.toGrp K} (ht : ∀ χ, coord t χ = X χ)
    (σ : K ≃ₐ[F] K) :
    ∃ g : Lie.AffinePoints G K,
      adjoint G K g (lieKernelMapLinear G σ.toAlgHom
        (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t))) =
        Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t) := by
  rw [galoisTwist_vector]
  refine conj_of_orbit_eq d ?_ (coord_galoisTwist_point d σ ht) ht
  rw [← orbit_star]
  exact hX σ X rfl

end BaseChange

/-- The statement follows from rational realization of Galois-stable regular toral orbits
for quasi-split groups. -/
theorem stableToralClass_of (hS : QuasiSplitRegularLieOrbitRationalStatement) :
    StableToralClassStatement := by
  intro F K _ _ _ _ _ G _ _ d X hreg
  refine ⟨fun ⟨Y, hY⟩ => fixed_of_mem d hY, fun hq hX => ?_, fun Y hY =>
    ⟨mem_iff_conjugate d X hY, fun X' =>
      ⟨fun h' => orbit_eq_of_mem d hY h', fun ho => mem_of_orbit_eq d hY ho⟩⟩⟩
  obtain ⟨t, ht⟩ := exists_coord d X
  obtain ⟨Y, g, hg⟩ := hS hq d t (fun i => (ht _).trans_ne (hreg i))
    (fun σ => galois_conj_of_fixed d hX ht σ)
  exact ⟨Y, (mem_iff d X Y).mpr ⟨t, ht, g, hg⟩⟩

end Langlands.Endoscopy.Weighted.StableToralClassProof

namespace Langlands.Endoscopy.Weighted

/-- Rational realization of regular stable toral Lie classes. -/
theorem stableToralClassRational : StableToralClassStatement :=
  StableToralClassProof.stableToralClass_of quasiSplitRegularLieOrbitRational

end Langlands.Endoscopy.Weighted

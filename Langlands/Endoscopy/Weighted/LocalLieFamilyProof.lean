import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.Endoscopy.Weighted.LocalOrbitStandardProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.GeometricWeightProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction Opposite
open Langlands.AlgebraicGeometry.PointTopology
open LocalDuality Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace GeometricLie

/-- A geometric point fixing a vector whose full centralizer is the image of
a torus factors through that torus. -/
theorem exists_torus_point_of_full {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j₀ : T₀.toGrp ⟶ G)
    (w : Additive (lieKernel G K)) (hw : FullToralCentralizer K j₀ w.toMul)
    (u : Points K G) (hu : adjoint G K u w = w) :
    ∃ s : Points K T₀.toGrp, s ≫ j₀.hom.hom = u := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let X := (Lie.kernelBaseChangeEquiv F K G K).symm w.toMul
  let u' := (Lie.affineBaseChangeEquiv F K G K).symm u
  have hmem : u' ∈ (Lie.elementCentralizer (B.obj G) X).carrier
      ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))) := by
    rw [Lie.mem_elementCentralizer_adjoint_iff]
    have hid (x : Additive (lieKernel (B.obj G) K)) :
        (B.obj G).lieKernelMapLinear (Algebra.ofId K K) x = x :=
      congrArg Additive.ofMul (lieKernelMap_id (B.obj G) x.toMul)
    rw [hid]
    apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint]
    simp only [u', MulEquiv.apply_symm_apply]
    change adjoint G K u (Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K X)) =
      Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K X)
    simp only [X, MulEquiv.apply_symm_apply]
    exact hu
  rw [← hw.2] at hmem
  obtain ⟨s', hs'⟩ := SubgroupFunctor.mem_range.1 hmem
  refine ⟨Lie.affineBaseChangeEquiv F K T₀.toGrp K s', ?_⟩
  rw [← Lie.affineBaseChangeEquiv_target, hs']
  exact (Lie.affineBaseChangeEquiv F K G K).apply_symm_apply u

/-- A rational point whose extension to a Galois extension factors through a
monomorphism comes from a rational point of the source. -/
theorem mem_range_of_extend_eq {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {M G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] [IsAffine G.X.left]
    (i : M ⟶ G) [Mono i.hom.hom] (h : rationalPoints G) (n : Points K M)
    (hn : n ≫ i.hom.hom = GaloisPoint.extend F K G (AffineWeil.sectionsCoeffEquiv F G h)) :
    h ∈ (rationalPoints.map i).range := by
  have hfix : n ∈ GaloisPoint.fixedSubgroup F K M := by
    intro σ
    apply (cancel_mono i.hom.hom).1
    have hc := GaloisPoint.conjugate_extend F K G σ (AffineWeil.sectionsCoeffEquiv F G h)
    rw [← hn] at hc
    refine Eq.trans ?_ hc
    simp only [GaloisPoint.conjugate, affinePointMap_apply, Category.assoc]
  obtain ⟨n₀, hn₀⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K M n).2 hfix
  refine MonoidHom.mem_range.2 ⟨(AffineWeil.sectionsCoeffEquiv F M).symm n₀, ?_⟩
  apply (AffineWeil.sectionsCoeffEquiv F G).injective
  rw [AffineWeil.sectionsCoeffEquiv_target, MulEquiv.apply_symm_apply]
  apply GaloisPoint.extend_injective F K G
  rw [← hn, ← hn₀]
  simp only [GaloisPoint.extend, affinePointMap_apply, Category.assoc]

end GeometricLie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
local notation "K" => SeparableClosure F

/-- A pinned representative has finitely many rational Levi classes. -/
theorem LocalLevi.finite_leviClasses (C : LocalLevi π ρ S) {c : C.P.base.support → ℤ}
    (r : KostantRootMaps C.P.toSplitPinning c) (X : ToralPoint D K) (y : RationalLie.Space C.M)
    (hy : RationalPinned.Represents π ρ C.P C.L r y X) : Finite (LeviClasses y) := by
  obtain ⟨z, -, hu, _, -, -, -, -, g, hg, -⟩ := hy
  have hf := GeometricLie.full_of_pinning C.P (GeometricLie.weylUnitCentralizer _ _) C.weylM
    z.ξ z.x z.tangent hu
  rw [← hg] at hf
  obtain ⟨⟨T, j, hm, hj⟩, -⟩ := GeometricLie.toralConjugation C.M C.P.torus C.P.inclusion y g
    C.P.isMaximalTorus hf
  exact ((GeometricLie.weight C.M y T j hj).2 ((torusDuality F K T hm.1).1)).1

local instance llfPointTop {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

/-- Ambient stabilizers of rational Lie vectors are closed. -/
theorem LocalLevi.isClosed_stabilizer (C : LocalLevi π ρ S) (x : RationalLie.Space C.G) :
    IsClosed (stabilizer (rationalPoints C.G) x : Set (rationalPoints C.G)) :=
  (RationalLie.stabilizerStatement C.G x).1

/-- The ambient pinned torus is affine over the base, being isomorphic to
the Levi pinned torus. -/
theorem LocalLevi.isAffineHom_ambientTorus (C : LocalLevi π ρ S) :
    IsAffineHom C.Q.torus.toGrp.X.hom := by
  let e := (CommGroupScheme.groupHom C.torus.inv).hom.hom
  let e' := (CommGroupScheme.groupHom C.torus.hom).hom.hom
  have h₁ : e.left ≫ e'.left = 𝟙 _ := by
    rw [← Over.comp_left]
    change (CommGroupScheme.groupHom (C.torus.inv ≫ C.torus.hom)).hom.hom.left = _
    rw [Iso.inv_hom_id]
    rfl
  have h₂ : e'.left ≫ e.left = 𝟙 _ := by
    rw [← Over.comp_left]
    change (CommGroupScheme.groupHom (C.torus.hom ≫ C.torus.inv)).hom.hom.left = _
    rw [Iso.hom_inv_id]
    rfl
  have : IsIso e.left := ⟨e'.left, h₁, h₂⟩
  rw [← Over.w e]
  infer_instance

/-- Parameters of regular orbits are regular at every representative. -/
theorem toralRegular_of_toralOrbit (b : RegularParameter π ρ S) {X : ToralPoint D K}
    (hx : toralOrbit S X = b.val) : ToralRegular X := by
  obtain ⟨X', hX', hreg⟩ := b.2.1
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp (hX'.trans hx.symm)
  have hw' := leviWeyl_le S hw
  rw [leviWeyl_univ] at hw'
  obtain ⟨e, rfl⟩ := hw'
  intro j
  obtain ⟨i, rfl⟩ := e.val.indexEquiv.surjective j
  change weylPoint e.val.weightEquiv X' _ ≠ 0
  rw [weylPoint_root]
  exact hreg i

/-- The rational ambient stabilizer of the image of a pinned Levi
representative lies in the image of the Levi. -/
theorem LocalLevi.stabilizer_le_range (C : LocalLevi π ρ S) {c : C.P.base.support → ℤ}
    (r : KostantRootMaps C.P.toSplitPinning c) (b : RegularParameter π ρ S)
    (X : ToralPoint D K) (y : RationalLie.Space C.M) (hx : toralOrbit S X = b.val)
    (hy : RationalPinned.Represents π ρ C.P C.L r y X)
    (A : LieClassPoints (GeometricLie.Points K C.M) (GeometricLie.extend K C.M y))
    (a : LeviClasses y) :
    stabilizer (rationalPoints C.G) (GeometricLie.point K C.M C.i y A a) ≤
      (rationalPoints.map C.i).range := by
  intro h hh
  obtain ⟨z, hz, -, _, -, -, -, -, g, hg, -⟩ := hy
  have hreg := toralRegular_of_toralOrbit b hx
  let t := A.repr a
  let d : GeometricLie.Points K C.M := t.val
  let hK : GeometricLie.Points K C.G :=
    GaloisPoint.extend F K C.G (AffineWeil.sectionsCoeffEquiv F C.G h)
  let w₀ := Lie.targetMapLinear C.i K (d • (GeometricLie.extend K C.M y).val)
  have hp : (GeometricLie.extend K C.G (GeometricLie.point K C.M C.i y A a)).val = w₀ := by
    rw [GeometricLie.point_eq]
    change C.G.lieKernelMapLinear (Algebra.ofId F K)
      (Lie.targetMapLinear C.i F (GeometricLie.endpoint K C.M y t)) = _
    rw [lieKernelMapLinear_targetMapLinear]
    exact congrArg (Lie.targetMapLinear C.i K) (GeometricLie.extend_endpoint K C.M y t)
  have hfix : hK • w₀ = w₀ := by
    rw [← hp, ← GeometricLie.extend_smul, MulAction.mem_stabilizer_iff.1 hh]
  let m : GeometricLie.Points K C.M := g * d⁻¹
  let mi : GeometricLie.Points K C.G := m ≫ C.i.hom.hom
  let vP := Lie.targetMapLinear C.P.inclusion K
    (Lie.kernelBaseChangeLinearEquiv F K C.P.torus.toGrp K (Additive.ofMul z.ξ))
  have hm : mi • w₀ = Lie.targetMapLinear C.i K vP := by
    have hg' : vP = adjoint C.M K g (GeometricLie.extend K C.M y).val := hg.symm
    change adjoint C.G K (m ≫ C.i.hom.hom) w₀ = _
    rw [← lieKernelHomLinear_adjoint, hg']
    change Lie.targetMapLinear C.i K ((g * d⁻¹) • (d • (GeometricLie.extend K C.M y).val)) =
      Lie.targetMapLinear C.i K (g • (GeometricLie.extend K C.M y).val)
    rw [mul_smul, inv_smul_smul]
  have := C.isAffineHom_ambientTorus
  let CB := CommGroupScheme.baseChange (algebraBaseMap F K)
  let ξQ : lieKernel C.Q.toSplitPinning.torus.toGrp K :=
    Lie.targetMap (CommGroupScheme.groupHom (CB.map C.torus.hom)) K z.ξ
  have hw : Lie.targetMapLinear C.i K vP = Lie.targetMapLinear C.Q.inclusion K
      (Lie.kernelBaseChangeLinearEquiv F K C.Q.torus.toGrp K (Additive.ofMul ξQ)) := by
    change (Lie.targetMapLinear C.i K ∘ₗ Lie.targetMapLinear C.P.inclusion K) _ = _
    rw [← Lie.targetMapLinear_comp, C.commutes, Lie.targetMapLinear_comp]
    change Lie.targetMapLinear C.Q.inclusion K (Additive.ofMul
      (Lie.targetMap (CommGroupScheme.groupHom C.torus.hom) K
        (Lie.kernelBaseChangeEquiv F K C.P.torus.toGrp K z.ξ))) = _
    rw [← Lie.kernelBaseChangeEquiv_target]
    rfl
  have htQ : Ngo.IsToralTangent ξQ (C.A.coordinates X) := by
    intro ψ
    obtain ⟨χ, rfl⟩ := C.A.weight.surjective ψ
    rw [C.A.coordinates_apply]
    change X χ = (Lie.characterValue (C.A.weight χ)
      (z.ξ.val ≫ (CommGroupScheme.groupHom (CB.map C.torus.hom)).hom.hom) : DualNumber K).snd
    rw [← Lie.characterValue_comp, C.lattice χ, ← z.tangent, hz, C.L.coordinates_apply]
  have hfull := GeometricLie.full_of_pinning C.Q (GeometricLie.weylUnitCentralizer _ _) C.weylG
    ξQ (C.A.coordinates X) htQ (C.A.unit_discriminant hreg)
  rw [← hw] at hfull
  obtain ⟨s, hs⟩ := GeometricLie.exists_torus_point_of_full C.Q.inclusion _ hfull
    (mi * hK * mi⁻¹) (by
      rw [← hm]
      change (mi * hK * mi⁻¹) • mi • w₀ = mi • w₀
      rw [mul_smul, mul_smul, inv_smul_smul, hfix])
  have hcomm : CommGroupScheme.groupHom C.torus.inv ≫ C.P.inclusion ≫ C.i = C.Q.inclusion := by
    rw [C.commutes, ← Category.assoc]
    change CommGroupScheme.groupHom (C.torus.inv ≫ C.torus.hom) ≫ C.Q.inclusion = _
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  let n' : GeometricLie.Points K C.M :=
    s ≫ (CommGroupScheme.groupHom C.torus.inv ≫ C.P.inclusion).hom.hom
  have hn' : n' ≫ C.i.hom.hom = s ≫ C.Q.inclusion.hom.hom := by
    rw [← hcomm]
    simp only [n', Category.assoc]
    rfl
  let φ := C.M.affinePointsTarget C.i (CommAlgCat.of F K)
  have hn : φ (m⁻¹ * n' * m) = hK := by
    rw [map_mul, map_mul, map_inv]
    change (mi)⁻¹ * (n' ≫ C.i.hom.hom) * mi = hK
    rw [hn', hs]
    group
  let P := C.parabolics.chart 0
  have hi : IsClosedSubgroup C.i := P.inclusion ▸
    P.levi.isClosedSubgroup.comp P.parabolic.isClosedSubgroup
  have : Mono C.i.hom.hom := hi.mono_overHom
  exact GeometricLie.mem_range_of_extend_eq C.i h _ hn

/-- A pinned representative of a regular parameter carries the
representatives, finiteness, closedness and containment of a local orbit. -/
theorem LocalLevi.exists_localOrbit (C : LocalLevi π ρ S) {c : C.P.base.support → ℤ}
    (r : KostantRootMaps C.P.toSplitPinning c) (b : RegularParameter π ρ S)
    (X : ToralPoint D K) (y : RationalLie.Space C.M) (hx : toralOrbit S X = b.val)
    (hy : RationalPinned.Represents π ρ C.P C.L r y X) : Nonempty (LocalOrbit C.i y) :=
  have := C.finite_leviClasses r X y hy
  ⟨{ A := GeometricLie.representatives K C.M y
     closed := fun _ => C.isClosed_stabilizer _
     inside := fun a => C.stabilizer_le_range r b X y hx hy _ a }⟩

/-- For a pinned representative of a regular parameter there is a local
orbit, and on it a system of measures with compact mass one. -/
theorem localLieFamily (C : LocalLevi π ρ S) {V : Type w} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D) :
    LocalLieFamilyStatement C e := by
  intro h c r b X y hx hy
  obtain ⟨O⟩ := C.exists_localOrbit r b X y hx hy
  exact ⟨O, (localOrbitStandard C e h c r X y O hy).exists⟩

end Langlands.Endoscopy.Weighted

import Langlands.Global.AdelicConstantTermProfileEnveloping
import Langlands.Global.AdelicLeviCentreLeftAutomorphy

/-! # The constant-term exponent labels under the Levi centre action -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (fam : StandardParabolicFamily F G) {P R : StandardIndex F G fam.i fam.ν}
  {dM : ℕ} (hsM : SmoothOfRelativeDimension dM (fam.M P).X.hom)
  (hcalcM : AdelicDifferentialCommutator F (fam.M P) hsM)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p P) K)

local notation "A" => AdelicGroupPoints F G
local notation "D" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "Γ" => parabolicQuotientSubgroup F (fam.p P) (fam.iU P) (fam.l P)
local notation "jM" => fam.l P ≫ fam.p P
local notation "ιM" => map F (fam.M P) G jM
local notation "ιU" => map F (fam.U P) G (fam.iU P ≫ fam.p P)
local notation "Pa[" J "]" => map F (fam.P J) G (fam.p J)
local notation "Pim[" J "]" => (Pa[J]).toMonoidHom.range
local notation "rad[" J "]" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "Rader" => SubgroupFunctor.range (fam.iU R ≫ fam.p R)
local notation "Z" => AdelicEnvelopingCenter F (fam.M P) hsM
local notation "ω" => ComplexCharacterParameter F (fam.P R)
local notation "L" => RealCharacterDual F (fam.P R)

include hsmooth hcalc hK in
set_option maxHeartbeats 4400000 in
/-- The change from a Levi-centre left increment to a fixed ambient
right derivative holds along each split orbit used in the lower
constant term. It therefore preserves the finite split profile. -/
theorem constantTerm_hasSplitOrbitProfile_leviCentre (hRP : R ≤ P)
    {E : Finset (L →ₗ[ℝ] ℂ)} {n : ℕ} {φ dφ : A → ℂ}
    (hφ : IsAdelicSmoothFunction F G φ) (hφinv : IsLeftInvariantUnder F G Γ φ)
    (hdφinv : IsLeftInvariantUnder F G Γ dφ)
    (hprof : fam.HasSplitOrbitProfile R E n (fam.constantTerm R φ))
    (z : Z)
    (hact : HasLeviCentreLeftAction hsM hcalcM
      ((ιM).toMonoidHom.comp (ofInfinite F _).toMonoidHom) z φ dφ) :
    fam.HasSplitOrbitProfile R E n (fam.constantTerm R dφ) := by
  intro g
  letI : IsClosedImmersion (fam.p P).hom.hom.left := fam.isClosedImmersion_p P
  obtain ⟨q, k, hk, hg⟩ := hK.exists_eq g
  let a := adelicEnvelopingConjugation F G hsmooth (infinite F G k)⁻¹
    (pointEnvelopingMap F hsM hsmooth jM z.val)
  let f := adelicSliceOperatorValue hφ (D a)
  have hfU (u : AdelicGroupPoints F (fam.U P)) (x : A) : f (ιU u * x) = f x := by
    simpa only [one_mul] using adelicSliceOperatorValue_leftCovariance hφ (D a)
      (fun y v => plotSmoothEnvelopingAction_leftTranslation hcalc y a v) (ιU u) 1
      (fun x => by rw [one_mul]; exact hφinv _ (Subgroup.mem_sup_left ⟨u, rfl⟩) x) x
  have hdfU (u : AdelicGroupPoints F (fam.U P)) (x : A) : dφ (ιU u * x) = dφ x :=
    hdφinv _ (Subgroup.mem_sup_left ⟨u, rfl⟩) x
  have hEq : ∀ x ∈ Pim[P], dφ (x * k) = f (x * k) := by
    rintro _ ⟨q, rfl⟩
    change dφ (Pa[P] q * k) = f (Pa[P] q * k)
    obtain ⟨u, hu⟩ := ParabolicSliceAutomorphy.exists_map_eq_radical_mul_leviProjection fam P q
    rw [hu, mul_assoc, hdfU, hfU]
    exact HasLeviCentreLeftAction.rightEnveloping_on_slice hsmooth hsM hcalc hcalcM jM
      hact (fam.isCompatible P).levi.isConnectedReductive hφ k (fam.leviProjection P q)
  let X := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AdeleRing (𝓞 F) F)))
  have hsub : Pim[R] ≤ Pim[P] := by
    intro x hx
    exact SubgroupFunctor.mem_range.mp ((fam.le_iff_range_le R P).mp hRP X
      (SubgroupFunctor.mem_range.mpr hx))
  have hUsub : rad[R] ≤ Pim[P] := by
    intro u hu
    obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hu
    apply hsub
    let : IsClosedImmersion (fam.p R).hom.hom.left := fam.isClosedImmersion_p R
    exact ⟨map F _ _ (fam.iU R) v, (map_comp_apply_of_hom (p := fam.p R) (fam.iU R) v).symm⟩
  have hCT (b : fam.positiveSplitComponent R) :
      fam.constantTerm R dφ (Pa[R] b.val * g) = fam.constantTerm R f (Pa[R] b.val * g) := by
    unfold constantTerm subgroupConstantTerm
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    let u : rad[R] := x.out
    have hmem : u.val * (Pa[R] b.val * Pa[P] q) ∈ Pim[P] :=
      (Pim[P]).mul_mem (hUsub u.property)
        ((Pim[P]).mul_mem (hsub ⟨b.val, rfl⟩) ⟨q, rfl⟩)
    simpa only [← hg, mul_assoc, u] using hEq _ hmem
  obtain ⟨p, hp⟩ := constantTerm_hasSplitOrbitProfile_enveloping hsmooth hcalc fam hRP hφ hφinv hprof a g
  exact ⟨p, fun b => (hCT b).trans (hp b)⟩

include hsmooth hcalc hK in
/-- In the constant term after a Levi-centre derivative, the same labels
can be used with the same bound on the polynomial orbits. -/
theorem exists_constantTerm_leviCentre_decomposition (hRP : R ≤ P)
    {I : Type*} [Fintype I] (lam : I → ω) {n : ℕ} {φ dφ : A → ℂ}
    (hφ : IsAdelicSmoothFunction F G φ) (hφinv : IsLeftInvariantUnder F G Γ φ)
    (hdφinv : IsLeftInvariantUnder F G Γ dφ)
    (z : Z)
    (hact : HasLeviCentreLeftAction hsM hcalcM
      ((ιM).toMonoidHom.comp (ofInfinite F _).toMonoidHom) z φ dφ)
    (v : I → A → ℂ) (hv : ∀ i, fam.HasPolynomialOrbit R (lam i) n (v i))
    (hdec : fam.constantTerm R φ = ∑ i, v i) :
    ∃ v' : I → A → ℂ, (∀ i, fam.HasPolynomialOrbit R (lam i) n (v' i)) ∧
      fam.constantTerm R dφ = ∑ i, v' i := by
  have hp := hasSplitOrbitProfile_of_decomposition fam R hv
  rw [← hdec] at hp
  exact (constantTerm_hasSplitOrbitProfile_leviCentre hsmooth hcalc fam hsM hcalcM hK hRP
    hφ hφinv hdφinv hp z hact).exists_decomposition_with_labels fam R lam

end Langlands.Global.StandardParabolicFamily

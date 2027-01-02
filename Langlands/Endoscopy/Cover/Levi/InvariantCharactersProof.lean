import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Rational.DynamicCentralizerCocenterComparison
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Integral characters of the abelian quotient of a connected reductive group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- For split tori, compute both lattice maps of the supplied quotient directly.
The zero cocharacter in the ambient group selects all its coroots. -/
private theorem splitCocenterLattices {K : Type u} [Field K]
    {M D : GroupScheme (Spec (CommRingCat.of K))} (hM : IsConnectedReductive M)
    {d : D ⟶ M} (hd : IsDerivedSubgroup d)
    {S A : CommGroupScheme (Spec (CommRingCat.of K))}
    {j : S.toGrp ⟶ M} (hj : IsMaximalTorus j) (hS : IsSplitTorus S.toGrp)
    {q : M ⟶ A.toGrp} (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q)
    (hA : IsSplitTorus A.toGrp) :
    letI := hj.2.1.mono
    let f := leviTorusMap j q
    Function.Surjective (fun ν : cocharacterLattice S => ν ≫ f) ∧
    Function.Injective (characterLattice.precompose f) ∧
    ∀ χ, χ ∈ (characterLattice.precompose f).toIntLinearMap.range ↔
      ∀ w ∈ weylImage j, w χ = χ := by
  let := hM.isAffineHom
  let := hM.smooth
  let : LocallyOfFiniteType M.X.hom := inferInstance
  let := hj.2.1.mono
  obtain ⟨J, _, P, hP, _⟩ := rootDatumExistence K M hM S hS j hj
  have hc := characterLattice.cocenter_coweight_comparison_of_structuralInputs
    rootDatumExistence derivedSubgroupSemisimple derivedMaximalTorusProductSurjectivity
    derivedMaximalTorusIntersection hP hP (𝟙 M) (Category.comp_id j) hM d hd hj hj.2.1
    q hq hS hA 0 (by ext α; simp)
  refine ⟨cocenter_cocharacter_surjective_of_product_of_intersection d hd j q hq hS hA
    (derivedMaximalTorusProductSurjectivity K M D S d j hM hd hj)
    (derivedMaximalTorusIntersection K M D S d j hM hd hj), hc.1, fun χ => ?_⟩
  constructor
  · rintro ⟨ψ, rfl⟩ _ ⟨n, rfl⟩
    let ρ : rationalCharacters M := Additive.ofMul (q ≫ CommGroupScheme.groupHom ψ)
    have he : leviTorusMap j q ≫ ψ = torusCharacterRestrict j ρ := by
      change Additive.ofMul ((j ≫ q) ≫ CommGroupScheme.groupHom ψ) =
        Additive.ofMul (j ≫ q ≫ CommGroupScheme.groupHom ψ)
      rw [Category.assoc]
    change weylAction j n (leviTorusMap j q ≫ ψ) = leviTorusMap j q ≫ ψ
    rw [he, weylAction_torusCharacterRestrict]
  · intro hχ
    apply (hc.2 χ).mpr
    intro i _
    obtain ⟨n, σ, hn, hσ⟩ := hP.2.2 i
    let n' : normalizerPoints j := ⟨n, σ, hn⟩
    have hfix : P.reflection i χ = χ := by
      rw [← hσ, characterAut_apply, ← weylAction_eq j (n := n') hn]
      exact hχ _ ⟨n', rfl⟩
    rw [P.reflection_apply, sub_eq_self] at hfix
    have h := congrArg (P.coroot' i) hfix
    rw [map_smul, map_zero, show P.coroot' i (P.root i) = 2 from P.coroot_root_two i,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (by norm_num)

/-- The fppf abelian quotient exists, and restriction identifies its integral
characters with the Weyl invariants over every field splitting the maximal torus. -/
theorem leviInvariantCharacters : LeviInvariantCharactersStatement.{u} := by
  intro F _ M hM
  let := hM.isAffineHom
  let := hM.smooth
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F M
  constructor
  · obtain ⟨A, q, _, hq, hA, _⟩ := cocenterQuotientExistence F M D d hM hd
    exact ⟨A, q, hA, hd.2 ▸ hq⟩
  intro A q hq S j hj K _ _ B hS
  have hqd : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q := by
    rw [hd.2]
    exact hq.2
  have hA : IsSplitTorus (B.obj A).toGrp :=
    DynamicCentralizerCocenterComparison.cocenter_isSplitTorus K hM hj hS hd hqd
  let b := algebraBaseMap F K
  let G := GroupScheme.baseChange b
  have hMK : IsConnectedReductive (G.obj M) := connectedReductiveFieldExtensionStatement F K M hM
  have hdK : IsDerivedSubgroup (G.map d) :=
    hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b M)
  have hjK : IsMaximalTorus (T := B.obj S) (G.map j) :=
    (maximalTorusBaseChange F K M S j hj.1 hj.2.1).mp hj
  have hqK : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (G.map d)) (G.map q) := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact hqd.baseChange b
  have hc := splitCocenterLattices hMK hdK hjK hS hqK hA
  have he : B.map (leviTorusMap j q) =
      leviTorusMap (S := B.obj S) (A := B.obj A) (G.map j) (G.map q) := by
    change Additive.ofMul (G.map (j ≫ q)) = _
    rw [Functor.map_comp]
    rfl
  refine ⟨hA, ?_⟩
  dsimp only [characterLattice.baseChangePullback]
  rw [he]
  exact hc

end Langlands.Endoscopy.Cover

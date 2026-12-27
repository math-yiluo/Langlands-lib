import Langlands.Stabilization.Geometric.LeviChamberLocalization
import Langlands.Stabilization.Geometric.RelativeCharacterSpan
import Langlands.Stabilization.Geometric.LeviPointwise
import Langlands.Stabilization.Geometric.LeviFamilySplitting

/-! # Weyl orbit reduction for localized linear forms -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global Langlands.GMFamily
open Langlands.Stabilization.Ordinary.TestRestrictions MulAction
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

section Orbits

variable {ι Λ : Type*} (C : CuspidalFamily ι Λ) (M : Λ) (rank : Λ → ℕ)
  (W : Type*) [Group W] [MulAction W Λ]

/-- Outside the orbit, if the second induction parameter has not decreased,
one complementary cuspidal factor excludes the indicated Levi. -/
def CuspidalFamily.Excludes (f : ∀ i, C.H i) : Prop :=
  ∀ L ∉ orbit W M, rank M ≤ rank L → ∀ v : ι,
    ∃ j, j ≠ v ∧ f j ∈ C.spaces j ∧ ¬C.contains j (C.atPlace j L)

theorem CuspidalFamily.excludes_of_two {f : ∀ i, C.H i} {i j : ι} (hne : i ≠ j)
    (hi : f i ∈ C.spaces i) (hj : f j ∈ C.spaces j)
    (di : C.detects M rank W i) (dj : C.detects M rank W j) :
    C.Excludes M rank W f := by
  intro L ho hr v
  by_cases e : i = v
  · exact ⟨j, e ▸ hne.symm, hj, fun h => (not_lt_of_ge hr) (dj L ho h)⟩
  exact ⟨i, e, hi, fun h => (not_lt_of_ge hr) (di L ho h)⟩

theorem CuspidalFamily.excludes_of_detects [Fintype ι]
    (h : ∀ j, C.detects M rank W j) (f : ∀ i, C.H i) (hf : AtTwo C.spaces f) :
    C.Excludes M rank W f := by
  obtain ⟨i, j, hn, hi, hj⟩ := hf
  exact C.excludes_of_two M rank W hn hi hj (h i) (h j)

variable {s : Finset ι} {J : ∀ i, Submodule ℂ (C.H i)}
  {A : Type*} (L : Λ)

/-- The complementary evaluations factor through constant terms and
the local weighted coordinate map vanishes at lower rank. -/
def EpsilonData.OffOrbit (E : EpsilonData s J A) : Prop :=
  (∀ i, LinearMap.ker (C.constantTerm i (C.atPlace i L)) ≤ LinearMap.ker (E.b i)) ∧
    (rank L < rank M → ∀ v, E.a v = 0)

variable [Fintype ι] {T : Type*} [AddCommGroup T] [Module ℂ T]
  {X : ι → Type*} [∀ i, Nonempty (X i)] {p : MultilinearMap ℂ C.H T}
  (D : ProductEvaluation p X)

theorem EpsilonData.localized_zero (E : EpsilonData s J A)
    (ho : L ∉ orbit W M) (he : E.OffOrbit C M rank L)
    {Q : (∀ i, C.H i) → Prop}
    (hq : ∀ f, Q f → C.Excludes M rank W f ∧ E.Allowed f) :
    products p Q ≤ LinearMap.ker (E.localized D) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hex, ha⟩ := hq f hf
  apply LinearMap.mem_ker.mpr
  funext x
  change D.epsilonExtension s J E.a E.b (p f) (E.loc x) = 0
  rw [D.epsilonExtension_product s J E.a E.b f ha]
  refine Finset.sum_eq_zero fun v _ => ?_
  split
  · by_cases h : rank L < rank M
    · rw [he.2 h v]; exact zero_mul _
    obtain ⟨j, hj, hc, hn⟩ := hex L ho (le_of_not_gt h) v
    have hz : E.b j (f j) = 0 := he.1 j (mem_cuspidal.mp hc _ hn)
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    rw [hz]
    rfl
  · rfl

end Orbits

section Characters

open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
  {N G : GroupScheme (Spec (CommRingCat.of F))} (m : N ⟶ G)
  {Λ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Λ → Submodule ℝ E}
  {W : Type*} [Group W] [Finite W] [MulAction W Λ]
  {B : Type*} [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
  {U : Type*} [Group U] [MulAction U B]
  (H : LeviChamberLocalization R a W U B) (ha : ∀ L, IsLeviSpace R (a L))
  (M : Λ) (C : CuspidalFamily V Λ) (j : V)
  (hi : Function.Injective a) (hg : Module.finrank ℝ (relativeHeight m) = relativeRank R (a M))
  (e : familyHeight m j.val ≃ₗ[ℝ] H.b M)
  (hc : ∀ L, C.contains j (C.atPlace j L) → H.contains M L)
  (hN : IsConnectedReductive N) (hG : IsConnectedReductive G)

include ha hi hg e hc hN hG in
theorem LeviChamberLocalization.detects_of_characters
    (span : ∀ χ, ∃ n : ℤ, n ≠ 0 ∧ n • χ ∈ relativeCharacters (AtPlace F j.val) m) :
    C.detects M (fun L => relativeRank R (a L)) W j := by
  have hb : Function.Bijective (projectRelative (algebraBaseMap F (AtPlace F j.val)) m) :=
    ⟨(projectRelative_injective_iff m).mpr span, projectRelative_surjective m hN hG⟩
  exact H.detects ha M C j hi (e.finrank_eq.symm.trans
    ((LinearEquiv.ofBijective _ hb).finrank_eq.trans hg)) hc

include ha hi hg e hc hN hG in
theorem LeviChamberLocalization.detects_of_split
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ N)
    (ht : IsSplitTorus T.toGrp) (hmax : IsMaximalTorus i) :
    C.detects M (fun L => relativeRank R (a L)) W j := by
  have hb := projectRelative_bijective_of_split_maximal (K := AtPlace F j.val) m hN hG i ht hmax
  exact H.detects ha M C j hi (e.finrank_eq.symm.trans
    ((LinearEquiv.ofBijective _ hb).finrank_eq.trans hg)) hc

end Characters

namespace ParabolicTerms

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
  (M : P.Levi) (rank : P.Levi → ℕ)
  {W : Type*} [Group W] [Fintype W] [MulAction W P.Levi] (orders : P.OrbitOrders M W)
  (C : CuspidalFamily V P.Levi) {X : V → Type*} [∀ i, Nonempty (X i)]
  {p : MultilinearMap ℂ C.H TV.space} (D : ProductEvaluation p X)
  {Q : (∀ i, C.H i) → Prop} (hex : ∀ f, Q f → C.Excludes M rank W f)
  (t : TV.space) (ht : t ∈ products p Q)

include hex ht in
theorem sub_par_localized_orbit
    (hf : P.FiniteAt t)
    (ha : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)
    (horb : ∀ L ∈ orbit W M, (∑ᶠ γ, P.differenceTerm L t γ) = ∑ᶠ γ, P.differenceTerm M t γ)
    {s : P.Levi → Finset V} {J : P.Levi → ∀ i, Submodule ℂ (C.H i)}
    (E : ∀ L, EpsilonData (s L) (J L) (P.term L).basis.Γ)
    (he : ∀ L ∉ orbit W M, (E L).OffOrbit C M rank L)
    (hall : ∀ L ∉ orbit W M, ∀ f, Q f → (E L).Allowed f)
    (hval : ∀ L γ, (P.term L).endoscopicWeighted γ t - (P.term L).weighted γ t =
      (E L).localized D t γ) :
    P.endoscopicPar t - P.invariantPar t = (orders.relativeOrder : ℂ)⁻¹ *
      ∑ᶠ γ, (P.term M).coefficients.a γ * (E M).localized D t γ := by
  rw [P.sub_par_orbit t hf ha M orders horb]
  · simp only [differenceTerm, hval]
  intro L ho
  have hz : (E L).localized D t = 0 :=
    (E L).localized_zero C M rank W L D ho (he L ho)
      (fun f h => ⟨hex f h, hall L ho f h⟩) ht
  simp [differenceTerm, hval, hz]

include hex ht in
theorem stablePar_localized_orbit
    (horb : ∀ L ∈ orbit W M, P.stableBlock L t = P.stableBlock M t)
    {s : ∀ L, (P.term L).Endo → Finset V}
    {J : ∀ L, (P.term L).Endo → ∀ i, Submodule ℂ (C.H i)}
    (E : ∀ L e, EpsilonData (s L e) (J L e) ↥((P.term L).endo e).basis.Δ)
    (he : ∀ L ∉ orbit W M, ∀ e, (E L e).OffOrbit C M rank L)
    (hall : ∀ L ∉ orbit W M, ∀ e f, Q f → (E L e).Allowed f)
    (hval : ∀ L e δ, ((P.term L).endo e).stableWeighted δ t = (E L e).localized D t δ) :
    P.stablePar t = (orders.relativeOrder : ℂ)⁻¹ * ∑ e, (((P.term M).endo e).iota : ℂ) *
      ∑ᶠ δ, P.stableCoefficient M e δ * (E M e).localized D t δ := by
  rw [P.stablePar_orbit t M orders horb]
  · simp only [stableBlock, stableTerm, stableCoefficient, hval]
  intro L ho
  apply Finset.sum_eq_zero
  intro e _
  have hz : (E L e).localized D t = 0 :=
    (E L e).localized_zero C M rank W L D ho (he L ho e)
      (fun f h => ⟨hex f h, hall L ho e f h⟩) ht
  simp [stableTerm, hval, hz]

end ParabolicTerms
end Langlands.Stabilization.Geometric

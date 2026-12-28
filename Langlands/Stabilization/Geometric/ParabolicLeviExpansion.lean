import Langlands.Stabilization.Geometric.GeometricExpansionProof
import Langlands.Stabilization.Geometric.GeometricLeviExpansionProof
import Langlands.Stabilization.Geometric.OrbitalSupportProof
import Langlands.Stabilization.Geometric.ParabolicForms
import Langlands.Stabilization.Geometric.StableLeviAlignment

/-! # The parabolic forms from the proper Levi expansions -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r s

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V}
    {B : CoefficientCase.{u,v,w,r} F}

namespace GeometricLeviExpansion

/-- The data at one proper Levi, before enumerating the two finite index sets. -/
structure ParabolicRow (B : CoefficientCase.{u,v,w,r} F) (T : GeometricTests ζ V) where
  embedding : GlobalLeviEmbedding B.G G
  center : embedding.Center Z B.Z
  respects : center.RespectsCharacter ζ B.ζ
  inner : OrbitalLevis B
  lower : B.LowerFamilies
  order : ℕ
  ordinary : B.D.Γ → T.space →ₗ[ℂ] ℂ
  endoscopic : B.D.Γ → T.space →ₗ[ℂ] ℂ
  stable : ∀ d, (inner.weightedRows 0).Index d → T.space →ₗ[ℂ] ℂ

namespace ParabolicRow

variable (R : ParabolicRow B T)

abbrev Data (B : CoefficientCase.{u,v,w,r} F) := B.C.LeviDatum (fun _ => True)

def enumerate (B : CoefficientCase.{u,v,w,r} F) : Fin (Nat.card (Data B)) ≃ Data B :=
  letI := B.C.proper.reps.finite
  (Finite.equivFin (Data B)).symm

/-- The identity datum's stable distribution extended by zero outside
the induced stable domain. -/
def principal (h : B.G.toMultipleGroup.IsQuasiSplit) (δ : ↥B.D.Δ) :
    T.space →ₗ[ℂ] ℂ :=
  if hδ : δ.val ∈ R.inner.Δ then R.stable (.inr ⟨h⟩) ⟨δ.val,hδ⟩ else 0

/-- Proper representatives retain the auxiliary extension and its rational weight.
The identity representative has weight one. -/
def datum (hv : B.V = V) (d : Data B) : LeviEndoscopicTerm.{u,v,w,r} T := by
  subst V
  cases d with
  | inl e =>
    let E := B.C.proper.aux e.val
    exact ⟨E.H, E.quasiSplit, E.center, E.character, E.tests, E.basis,
      R.lower.C e.val, E.weight, R.stable (.inl e)⟩
  | inr h =>
    exact ⟨B.G, h.down, B.Z, B.ζ, B.T, B.D, B.C, 1, R.principal h.down⟩

def term (hv : B.V = V) : LeviTerm.{u,v,w,r} T := by
  subst V
  exact {
    M := B.G
    embedding := R.embedding
    torus := B.Z
    center := R.center
    character := B.ζ
    respects := R.respects
    tests := B.T
    basis := B.D
    coefficients := B.C
    weylCard := R.order
    weighted := R.ordinary
    endoscopicWeighted := R.endoscopic
    Endo := Fin (Nat.card (Data B))
    endo := fun i => R.datum rfl (enumerate B i) }

variable (hv : B.V = V)

/-- Recognition of the distinguished representative in the finite enumeration.
Only used when the Levi itself is quasi-split. -/
def distinguished : (R.term hv).Endo → Prop := by
  subst V
  exact fun i => (enumerate B i).isRight

variable (f : T.space)

theorem term_order : (R.term hv).weylCard = R.order := by subst V; rfl

theorem invariant_sum :
    (∑ᶠ γ, (R.term hv).coefficients.a γ * (R.term hv).weighted γ f) =
      ∑ᶠ γ, B.C.a γ * R.ordinary γ f := by subst V; rfl

theorem endoscopic_sum (hc : B.C.Covers orbital R.inner.ΓE R.inner.ΔE) :
    (∑ᶠ γ, (R.term hv).coefficients.aEnd γ * (R.term hv).endoscopicWeighted γ f) =
      R.inner.endoscopicWeighted (fun γ => R.endoscopic γ f) := by
  subst V
  change (∑ᶠ γ, B.C.aEnd γ * R.endoscopic γ f) = _
  rw [OrbitalLevis.endoscopicWeighted, finsum_mem_def]
  refine finsum_congr fun γ => ?_
  by_cases h : γ ∈ R.inner.ΓE
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h, show B.C.aEnd γ = 0 from not_ne_iff.mp (mt (hc.2.1 γ) h), zero_mul]

private theorem principal_sum (h : B.G.toMultipleGroup.IsQuasiSplit)
    (hs : R.inner.Δ ⊆ B.D.Δ) :
    (∑ᶠ δ : ↥B.D.Δ, B.C.stable orbital h δ * R.principal h δ f) =
      ∑ᶠ δ : ↥R.inner.Δ, B.C.b h δ.val * R.stable (.inr ⟨h⟩) δ f := by
  let g := fun δ : ↥B.D.Δ => B.C.stable orbital h δ * R.principal h δ f
  have he : (∑ᶠ δ, g δ) = ∑ᶠ δ ∈ Set.range (Set.inclusion hs), g δ := by
    rw [finsum_mem_def]
    refine finsum_congr fun δ => ?_
    by_cases hδ : δ.val ∈ R.inner.Δ
    · exact (Set.indicator_of_mem (show δ ∈ Set.range (Set.inclusion hs) from
        ⟨⟨δ.val,hδ⟩, Subtype.ext rfl⟩) g).symm
    have hn : δ ∉ Set.range (Set.inclusion hs) := by
      rintro ⟨x,rfl⟩
      exact hδ x.property
    rw [Set.indicator_of_notMem hn]
    simp [g, principal, hδ]
  rw [he, finsum_mem_range (Set.inclusion_injective hs)]
  refine finsum_congr fun δ => ?_
  change B.C.b h δ.val * R.principal h ⟨δ.val,hs δ.property⟩ f = _
  rw [principal, dite_eq_left δ.property]

def rows (f : T.space) := R.inner.weightedRows (fun γ => R.endoscopic γ f)

theorem datum_sum (hs : R.inner.Δ ⊆ B.D.Δ) (d : Data B) :
    ((R.datum hv d).iota : ℂ) * (∑ᶠ δ,
      (R.datum hv d).coefficients.stable orbital (R.datum hv d).quasiSplit δ *
      (R.datum hv d).stableWeighted δ f) =
    (R.rows f).weight d * ∑ᶠ i, (R.rows f).coeff d i * R.stable d i f := by
  subst V
  cases d with
  | inl e =>
    congr 1
    refine finsum_congr fun i => ?_
    exact congrArg (fun a => a * R.stable (.inl e) i f) (R.lower.uses e.val i).2.1.symm
  | inr h =>
    change ((1 : ℚ) : ℂ) * _ = (1 : ℂ) * _
    rw [Rat.cast_one]
    exact congrArg (fun a : ℂ => 1 * a) (R.principal_sum f h.down hs)

theorem stable_sum (hs : R.inner.Δ ⊆ B.D.Δ) :
    (∑ i : (R.term hv).Endo, (((R.term hv).endo i).iota : ℂ) *
      ∑ᶠ δ, ((R.term hv).endo i).coefficients.stable orbital ((R.term hv).endo i).quasiSplit δ *
        ((R.term hv).endo i).stableWeighted δ f) =
      (R.rows f).evaluate (fun d i => R.stable d i f) := by
  subst V
  let g := fun d : Data B =>
    (R.rows f).weight d * ∑ᶠ i, (R.rows f).coeff d i * R.stable d i f
  refine Eq.trans ?_ (finsum_comp_equiv (enumerate B) (f := g))
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => R.datum_sum rfl f hs (enumerate B i)

theorem ordinary_laws
    (hc : B.C.Covers orbital R.inner.ΓE R.inner.ΔE) (hi : R.inner.OrbitalComparison)
    (ho : ∀ γ, B.C.a γ ≠ 0 → γ ∈ B.D.Γorb)
    (hw : ∀ γ ∈ B.D.Γorb, R.endoscopic γ f = R.ordinary γ f) :
    (∀ γ, (R.term hv).coefficients.aEnd γ = (R.term hv).coefficients.a γ) ∧
    (∀ γ, γ ∉ (R.term hv).basis.Γorb → (R.term hv).coefficients.a γ = 0) ∧
    ∀ γ ∈ (R.term hv).basis.Γorb, (R.term hv).endoscopicWeighted γ f =
      (R.term hv).weighted γ f := by
  subst V
  refine ⟨?_, fun γ h => not_ne_iff.mp (mt (ho γ) h), hw⟩
  change ∀ γ, B.C.aEnd γ = B.C.a γ
  intro γ
  by_cases h : γ ∈ R.inner.ΓE
  · exact hi.1 γ h
  exact (not_ne_iff.mp (mt (hc.2.1 γ) h)).trans (not_ne_iff.mp (mt (hc.1 γ) h)).symm

theorem stable_laws (N : Submodule ℂ T.space)
    (hu : ∀ d i, ∀ g ∈ N, R.stable d i g = 0)
    (hp : ∀ (e : B.C.proper.reps.Index) i, R.stable (.inl ⟨e,trivial⟩) i = 0) :
    (∀ e, ¬ R.distinguished hv e → ∀ δ, ((R.term hv).endo e).stableWeighted δ = 0) ∧
    ∀ e, R.distinguished hv e → ∀ δ, ∀ g ∈ N, ((R.term hv).endo e).stableWeighted δ g = 0 := by
  subst V
  constructor
  · intro e
    change ¬ (enumerate B e).isRight → ∀ δ,
      (R.datum rfl (enumerate B e)).stableWeighted δ = 0
    cases enumerate B e with
    | inl a => exact fun _ => hp a.val
    | inr h => exact fun hn => (hn rfl).elim
  · intro e
    change (enumerate B e).isRight → ∀ δ, ∀ g ∈ N,
      (R.datum rfl (enumerate B e)).stableWeighted δ g = 0
    cases enumerate B e with
    | inl a => simp
    | inr h =>
      intro _ δ g hg
      change R.principal h.down δ g = 0
      unfold principal
      split
      · exact hu _ _ _ hg
      · rfl

end ParabolicRow

variable {A : CoefficientCase.{u,v,w,r} F} {L : OrbitalLevis A}
    (X : GeometricLeviExpansion.{u,v,w,r,s} L)

/-- Use the common ambient Weyl order, the families used in the recursion
at the proper Levis and the invariant weighted forms. -/
structure ParabolicData where
  ambient : ℕ
  positive : 0 < ambient
  weyl : ∀ j, Nat.card (X.weyl j).levis.group = ambient
  lower : ∀ j, (L.levi j).M.LowerFamilies
  ordinary : ∀ j, (L.levi j).M.D.Γ → A.T.space →ₗ[ℂ] ℂ

namespace ParabolicData

variable {X} (P : X.ParabolicData)

def row (j : L.Index) : ParabolicRow (L.levi j).M A.T where
  embedding := (L.levi j).embedding
  center := (L.levi j).center
  respects := (L.levi j).character
  inner := X.inner j
  lower := P.lower j
  order := Nat.card (X.weyl j).project.ker
  ordinary := P.ordinary j
  endoscopic := X.I j
  stable := X.S j

def indices (L : OrbitalLevis A) : Fin (Nat.card L.Index) ≃ L.Index :=
  letI := L.finite
  (Finite.equivFin L.Index).symm

/-- The terms of III §2 using the embeddings, weights and stable
weighted forms from I §10. -/
def parabolic : ParabolicTerms.{u,v,w,r} A.T where
  Levi := Fin (Nat.card L.Index)
  term := fun i => (P.row (indices L i)).term (L.levi (indices L i)).places
  weylCard := P.ambient

def principal (i : P.parabolic.Levi) : (P.parabolic.term i).Endo → Prop :=
  (P.row (indices L i)).distinguished (L.levi (indices L i)).places

theorem ratio (i : P.parabolic.Levi) : P.parabolic.weylRatio i = X.ratio (indices L i) := by
  let j := indices L i
  change (((P.row j).term (L.levi j).places).weylCard : ℂ) / P.ambient =
    (Nat.card (X.weyl j).project.ker : ℂ) / Nat.card (X.weyl j).levis.group
  rw [ParabolicRow.term_order, P.weyl]
  rfl

def ordinarySum (f : A.T.space) : ℂ :=
  ∑ᶠ j, X.ratio j * ∑ᶠ γ, (L.levi j).M.C.a γ * P.ordinary j γ f

private theorem reindex (a : P.parabolic.Levi → ℂ) (b : L.Index → ℂ)
    (h : ∀ i, a i = b (indices L i)) :
    (∑ i, P.parabolic.weylRatio i * a i) = ∑ᶠ j, X.ratio j * b j := by
  rw [← finsum_comp_equiv (indices L), finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (P.ratio i) (h i)

theorem invariantPar (f : A.T.space) : P.parabolic.invariantPar f = P.ordinarySum f := by
  unfold ParabolicTerms.invariantPar ordinarySum
  apply P.reindex
  exact fun i => (P.row _).invariant_sum (L.levi (indices L i)).places f

theorem endoscopicPar (f : A.T.space)
    (hc : ∀ j, (L.levi j).M.C.Covers orbital (X.inner j).ΓE (X.inner j).ΔE) :
    P.parabolic.endoscopicPar f = X.endoscopicSum f := by
  unfold ParabolicTerms.endoscopicPar endoscopicSum
  apply P.reindex
  exact fun i => (P.row _).endoscopic_sum (L.levi (indices L i)).places f (hc _)

theorem stablePar (f : A.T.space) (hr : ∀ j i, ((X.inner j).levi i).RestrictionLaws) :
    P.parabolic.stablePar f = X.stableSum f := by
  unfold ParabolicTerms.stablePar stableSum
  apply P.reindex
  intro i
  let j := indices L i
  have hs : (X.inner j).Δ ⊆ (L.levi j).M.D.Δ := by
    rw [(orbitalSupport (X.inner j)).2.2.1 (hr j)]
    exact Set.inter_subset_right
  exact (P.row j).stable_sum (L.levi j).places f hs

/-- The three geometric equations with the full group separated. The proper
Levi expansions for the endoscopic and residual forms use Theorem 10.1 of I,
before any local comparison for the ambient group. -/
theorem expansions (T : GeometricTrace A) (f : A.T.space)
    (hr : ∀ j i, ((X.inner j).levi i).RestrictionLaws)
    (ha : ∀ j γ, (L.levi j).M.C.a γ ≠ 0 → γ ∈ (X.inner j).Γ)
    (hi : T.invariant f - A.C.invariantForm orbital f =
      ∑ᶠ j, X.ratio j * ∑ᶠ γ ∈ (X.inner j).Γ, (L.levi j).M.C.a γ * P.ordinary j γ f)
    (hx : X.Inputs T f) :
    T.invariant f = P.parabolic.invariantPar f + ∑ᶠ γ, A.C.invariantTerm orbital f γ ∧
    T.endoscopic f = P.parabolic.endoscopicPar f + ∑ᶠ γ, A.C.endoscopicTerm orbital f γ ∧
    ∀ h, T.residual h f = P.parabolic.stablePar f + ∑ᶠ δ, A.C.residualTerm orbital f δ := by
  have hcov : A.C.Covers orbital Set.univ Set.univ :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
  obtain ⟨hi', he', hs', _⟩ :=
    ((geometricExpansion A.C).1 orbital hx.1).2.2.2.2.2 _ _ hcov
  simp only [finsum_mem_univ] at hi' he' hs'
  obtain ⟨_, _, he, hs⟩ := geometricLeviExpansion.2 X T f hx
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [P.invariantPar, ← hi' f, ← sub_eq_iff_eq_add, hi, ordinarySum]
    refine finsum_congr fun j => congrArg (X.ratio j * ·) ?_
    rw [finsum_mem_def]
    refine finsum_congr fun γ => ?_
    by_cases hg : γ ∈ (X.inner j).Γ
    · rw [Set.indicator_of_mem hg]
    rw [Set.indicator_of_notMem hg, not_ne_iff.mp (mt (ha j γ) hg), zero_mul]
  · rw [P.endoscopicPar f (fun j => (hx.2.2.2.1 j).2.2.1), ← he' f]
    exact sub_eq_iff_eq_add.mp he
  · rw [P.stablePar f hr, ← hs' h f]
    exact sub_eq_iff_eq_add.mp (hs h).2.1

end ParabolicData

end GeometricLeviExpansion
end Langlands.Stabilization.Geometric

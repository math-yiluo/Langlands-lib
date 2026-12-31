import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceCover
import Langlands.Endoscopy.Classification.LocalPrincipalClassScalar
import Langlands.Endoscopy.Classification.LocalPrincipalSignsProof

/-! # Finite lists of Levi rows for a chamber incidence -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open SimultaneousTransfer HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex Filter PrincipalCuts
open scoped Classical
universe u v w i g r o a b d

private theorem one_fibre {J : Type*} {k : J → ℕ} {T : ∀ j, Fin (k j) → Type*}
    {I : Type*} (b : J) (j : Fin (k b)) (hb : ∀ b', Fin (k b') → b' = b)
    (hj : ∀ j' : Fin (k b), j' = j) (e : ∀ b' t, T b' t ≃ I) :
    Function.Bijective (fun q : Σ b', Σ t, T b' t => e q.1 q.2.1 q.2.2) := by
  constructor
  · rintro ⟨b₁, j₁, x⟩ ⟨b₂, j₂, y⟩ h
    obtain rfl := hb b₁ j₁
    have h₂ := hb b₂ j₂
    subst b₂
    have h₁ := hj j₁
    have h₂ := hj j₂
    subst j₁ j₂
    have he : x = y := (e b₁ j).injective h
    subst y
    rfl
  · exact fun x => ⟨⟨b, j, (e b j).symm x⟩, (e b j).apply_symm_apply x⟩

private theorem single_index {k : ℕ} {T : Fin k → Type*} {I : Type*} (j : Fin k)
    (hj : ∀ j' : Fin k, j' = j) (e : ∀ t, T t ≃ I) :
    Function.Bijective (fun q : Σ t, T t => e q.1 q.2) := by
  constructor
  · rintro ⟨j₁, x⟩ ⟨j₂, y⟩ h
    have h₁ := hj j₁
    have h₂ := hj j₂
    subst j₁ j₂
    exact congrArg (Sigma.mk j) ((e j).injective h)
  · exact fun x => ⟨⟨j, (e j).symm x⟩, (e j).apply_symm_apply x⟩

set_option maxHeartbeats 1800000 in
theorem PrincipalData.ChambersOver.scalar
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {A : Y.PrincipalData} (ha : A.ChambersOver F) (hp : Replete A.rows)
    (hb : Bifactor.LeviBifactorStatement.{b,b,g})
    (hf : CentralFamilyStatement.{b,g,g,b,g})
    (ht : Descent.ChamberStatement.{g,b}) (ho : Descent.ChamberStatement.{g,g}) :
    (Y.ofRowsOver F A.ordinary A.descent A.cut A.rows).enlarge.ScalarClasses := by
  obtain ⟨h₁,h₂,h₃,h₄,hl⟩ := ha
  dsimp only [PrincipalData.ScalarClasses, PrincipalData.enlarge, ofRowsOver]
  refine ⟨h₁,h₂,fun s hs => (h₃ s hs).1,fun q hq => (h₄ q hq).1,fun s hs φ ψ => ?_⟩
  obtain ⟨C,V,χ,hc,hv,he⟩ := hl s hs φ ψ
  refine ⟨C,V,χ,hc,hv,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨S,T,hS,hT,hI,hD⟩ := hn
  intro R hR
  obtain ⟨j,hx,hy⟩ := hI R hR
  have hsep := (hp R hR).1
  cases j with
  | none =>
    refine ⟨fun _ => 0, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j,
      fun _ j => Fin.elim0 j, ?_, ?_⟩
    · exact Descent.OnRay.cover_empty (z := C.a ^ n) hS hsep.1
        (fun i hi => (hx i.val i.property).mp hi rfl) (fun q => Fin.elim0 q.2.1)
    · intro b
      exact Descent.OnRay.cover_empty (z := (V b).a ^ n) (hT b) hsep.2
        (fun i hi => nomatch (hy b i.val i.property).mp hi) (fun q => Fin.elim0 q.1)
  | some b₀ =>
    have hq := (signs x.G).1 s hs b₀.val b₀.property
    let := (h₃ s hs).1
    let := (h₃ s hs).2
    let := (h₄ _ hq).1
    let := (h₄ _ hq).2
    obtain ⟨U,e,e',hfac,hsrc,htgt⟩ := (hD b₀).row hb hf hp hR
      (fun t ht => (hx t ht).mpr (by simp)) (fun y hy' => (hy b₀ y hy').mpr rfl)
    let k : ↥(weyl x.G s) → ℕ := fun b => if b = b₀ then 1 else 0
    have hk (b : ↥(weyl x.G s)) (j : Fin (k b)) : b = b₀ := by
      by_contra h
      have := j.isLt
      simp [k,h] at this
    let j₀ : Fin (k b₀) := ⟨0, by simp [k]⟩
    have hj (j : Fin (k b₀)) : j = j₀ := by
      have h := j.isLt
      simp [k] at h
      exact Fin.ext h
    let L : ∀ b : ↥(weyl x.G s), Fin (k b) →
        ↥(Row.enlarge {U | ∃ R ∈ A.rows, Row.Restricts F (A.cut s hs).data
          (A.descent (project x.G s b.val)).data U R}) :=
      fun b j => by have he := hk b j; subst b; exact U
    let E : ∀ b j, (L b j).val.source ≃ R.source :=
      fun b j => by have he := hk b j; subst b; exact e
    refine ⟨k,L,fun b j => E b j,?_,?_,?_⟩
    · intro b j
      have he := hk b j
      subst b
      exact hfac
    · let eS := Equiv.ofBijective _ (one_fibre b₀ j₀ hk hj E)
      apply Descent.OnRay.cover (z := C.a ^ n) ht hS hsep.1 eS (fun _ => rfl)
      rintro ⟨b,j,t⟩
      have he := hk b j
      subst b
      exact hsrc t
    · intro b
      by_cases he : b = b₀
      · subst b
        let E' : ∀ j, (L b₀ j).val.target ≃ R.target := fun _ => e'
        let eT := Equiv.ofBijective _ (single_index j₀ hj E')
        apply Descent.OnRay.cover (z := (V b₀).a ^ n) ho (hT b₀) hsep.2 eT (fun _ => trivial)
        exact fun q => htgt q.2
      · exact Descent.OnRay.cover_empty (z := (V b).a ^ n) (hT b) hsep.2
          (fun i hi => he (Option.some.inj ((hy b i.val i.property).mp hi).symm))
          (fun q => he (hk b q.1))

end Langlands.Endoscopy.Classification.PacketTable.GLComparison

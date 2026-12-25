import Langlands.Stabilization.Global.HeckeDeterminant
import Langlands.Automorphic.Unramified.HeckeEulerProductRigidityProof
import Langlands.Analysis.OperatorTraceProof

/-! # Simple endoscopic data over a fixed parameter class: proof

A preimage of `c(ψ)` under the transfer of a simple datum gives, at almost every
finite place, a semisimple lift of Frobenius in the embedded endoscopic subgroup
whose class is the Frobenius class of `ψ`. Its standard determinant is then both
the value of the character of the datum and, through the Satake polynomial, the
value of the character of `ψ` on every uniformizer. Rank-one Euler-product
rigidity identifies the two characters. Everything else follows formally.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
open CategoryTheory AlgebraicGeometry Filter Langlands.Global
open Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global

universe u i w r

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z X : HeckeStage F}

/-- Two Hecke characters, unramified with equal values on all uniformizers at
almost every finite place, are equal. -/
private theorem heckeCharacter_eq_of_eventually {χ η : HeckeCharacter F}
    (h : ∀ᶠ v in cofinite, χ.IsUnramifiedAt v ∧ η.IsUnramifiedAt v ∧
      ∀ π : (FiniteCompletion F v)ˣ,
        Valued.v (π : FiniteCompletion F v) = WithZero.exp (-1 : ℤ) →
        χ.finiteComponent v π = η.finiteComponent v π) : χ = η := by
  have hfin := Filter.eventually_cofinite.mp h
  have hS : ∀ v ∉ hfin.toFinset, χ.IsUnramifiedAt v ∧ η.IsUnramifiedAt v ∧
      ∀ π : (FiniteCompletion F v)ˣ,
        Valued.v (π : FiniteCompletion F v) = WithZero.exp (-1 : ℤ) →
        χ.finiteComponent v π = η.finiteComponent v π := fun v hv => by
    by_contra hc
    exact hv (hfin.mem_toFinset.mpr hc)
  obtain ⟨e, he⟩ := Automorphic.Unramified.heckeEulerProductRigidity.{0} F 1 1
    (fun _ => χ) (fun _ => η) hfin.toFinset (fun _ v hv => (hS v hv).1)
    (fun _ v hv => (hS v hv).2.1) (fun v hv π hπ => by
      simp only [Fin.prod_univ_one]
      rw [(hS v hv).2.2 π hπ])
  exact he 0

/-- The determinant obstruction: if the characters differ, the class of `ψ`
is not a transfer. -/
private theorem notMem_range_transfer {T : HeckeTransfer X.U X.D Z.U Z.D}
    {P : HeckeParameter Z K A N} {ψ : LinearParameters A N} {η ηψ : HeckeCharacter F}
    (hT : T.HasDeterminant P η) (hP : P.HasDeterminant ψ ηψ) (hne : η ≠ ηψ) :
    P.c ψ ∉ Set.range T.transfer.val := by
  rintro ⟨c', hc'⟩
  obtain ⟨S', S, b', b, -, hb, hm⟩ := (T.transfer.property c' (P.c ψ)).mp hc'
  have he : Z.U.almostEqual.r ⟨S, b⟩ ⟨P.bad ψ, (P.family ψ).val⟩ := Quotient.exact hb
  change ∀ᶠ v in cofinite, ∀ h : v ∉ S, ∀ k : v ∉ P.bad ψ,
    b.value v h = (P.family ψ).val.value v k at he
  apply hne
  apply heckeCharacter_eq_of_eventually
  filter_upwards [hT, hP, hm, he, T.bad.finite_toSet.compl_mem_cofinite,
    S'.finite_toSet.compl_mem_cofinite, S.finite_toSet.compl_mem_cofinite,
    (P.bad ψ).finite_toSet.compl_mem_cofinite] with v hTv hPv hmv hev hv hv' hvS hvP
  refine ⟨hTv.1, hPv.1, fun π hπ => ?_⟩
  obtain ⟨x, y, z, -, hx, -, hz⟩ := hmv hv hv' hvS
  have hz' : Quotient.mk _ z = (P.family ψ).val.value v hvP := hz.trans (hev hvS hvP)
  obtain ⟨w⟩ : Nonempty (FinitePlacesAbove K v) := inferInstance
  have hzx : (z.val, frobenius) ∈ (T.embedding v hv).datum.group := hx ▸ x.property
  have h1 := hTv.2 π hπ hv z hzx w
  have h2 := P.satake ψ v hvP w z hz'
  have h3 := hPv.2 π hπ w
  dsimp only at h1 h2
  apply Units.ext
  rw [← h1, ← h3, Matrix.det_eq_sign_charpoly_coeff, h2, Fintype.card_fin]

open scoped CategoryTheory.MonObj in
/-- A class outside the image of `q` contributes no isotypic part. -/
private theorem parts_notMem {X : HeckeStage F} {_ : IsAffineHom X.G.X.hom}
    {_ : LocallyOfFiniteType X.G.X.hom} (D : HeckeDiscrete X) {Q : Type r}
    (q : ↥(X.U.CA X.D) → Q) (t : ℝ) {c : Q} (h : c ∉ Set.range q) :
    ∀ E, E ∉ D.parts q t c := by
  rintro _ ⟨S, hS, a, -⟩
  exact h ⟨_, a.property.2⟩

open scoped CategoryTheory.MonObj in
/-- The compression to the closed span of no isotypic parts vanishes. -/
private theorem operator_eq_zero {X : HeckeStage F} {_ : IsAffineHom X.G.X.hom}
    {_ : LocallyOfFiniteType X.G.X.hom} (D : HeckeDiscrete X) {Q : Type r}
    (q : ↥(X.U.CA X.D) → Q) (t : ℝ) {c : Q} (h : c ∉ Set.range q) (f : X.D.space) :
    D.operator q t c f = 0 := by
  have hle : space (D.parts q t c) ≤ ⊥ :=
    Submodule.topologicalClosure_minimal _
      (iSup_le fun E : D.parts q t c => absurd E.property (parts_notMem D q t h E.val))
      (by rw [Submodule.bot_coe]; exact isClosed_singleton)
  have : Subsingleton (space (D.parts q t c)) :=
    ⟨fun x y => Subtype.ext (((Submodule.mem_bot ℂ).mp (hle x.property)).trans
      ((Submodule.mem_bot ℂ).mp (hle y.property)).symm)⟩
  exact Subsingleton.elim _ _

/-- A regrouped component at a class outside the image of `q` vanishes. -/
private theorem component_eq_zero {X : HeckeStage F} {Q : Type r}
    (q : ↥(X.U.CA X.D) → Q) (C : X.U.ClassParts X.D) {c : Q} (h : c ∉ Set.range q) :
    X.component q C c = 0 := by
  ext f
  exact Finsupp.mapDomain_of_notMem_range _ _ h

/-- The determinant obstruction for one simple datum. -/
private theorem excluded {E : Type i} {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem Z E}
    {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a)
    (ψ : LinearParameters A N) (e : J.simple) {η ηψ : HeckeCharacter F}
    (hT : (B.M e.val).T.HasDeterminant P η) (hP : P.HasDeterminant ψ ηψ) (hne : η ≠ ηψ) :
    J.Excluded ψ e := by
  have hout := notMem_range_transfer hT hP hne
  refine ⟨hout, fun t => Set.eq_empty_of_forall_notMem (parts_notMem _ _ t hout),
    fun C => component_eq_zero _ C hout, component_eq_zero _ _ hout,
    component_eq_zero _ _ fun hc => hout ?_, fun t Y => ?_⟩
  · obtain ⟨x, hx⟩ := hc
    exact ⟨x, hx⟩
  · simp only [HeckeSystem.SimpleFamily.traced, e.property, ↓reduceDIte]
    exact mul_eq_zero_of_right _ ((congrArg operatorTrace
      (operator_eq_zero (J.stage e).D _ t hout _)).trans operatorTrace_zero)

/-- Arthur (3.4.6)–(3.4.7): a simple datum whose determinant character differs
from that of `ψ` is excluded over `c(ψ)`, and the remaining simple data form a
set of at most two elements, at most one in odd degree or for a nontrivial
character. An injection of the simple data into `Bool` bounds them by two. -/
theorem heckeDeterminant : HeckeDeterminantStatement.{u, i, w} := by
  intro F _ _ K _ _ _ A N Z E W _ _ L a B P C' J ψ
  refine ⟨fun D ηψ hP => ?_, ?_⟩
  · have hexcl : ∀ e, D.η e ≠ ηψ → J.Excluded ψ e :=
      fun e he => excluded J ψ e (D.image e) hP he
    refine ⟨hexcl, ?_⟩
    let S : Set J.simple := {e | D.η e = ηψ}
    have hinj : Set.InjOn D.orthogonal S := fun e he f hf h =>
      D.distinguish (Prod.ext (he.trans hf.symm) h)
    have hfin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
    refine ⟨hfin.toFinset, fun e => hfin.mem_toFinset, ?_, fun hc => ?_, fun e he => ?_⟩
    · have hcard : hfin.toFinset.card ≤ (Finset.univ : Finset Bool).card :=
        Finset.card_le_card_of_injOn D.orthogonal
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          (fun a ha b hb h => hinj (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) h)
      simpa using hcard
    · refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha' : D.η a = ηψ := hfin.mem_toFinset.mp ha
      have hb' : D.η b = ηψ := hfin.mem_toFinset.mp hb
      exact D.unique a b (ha'.trans hb'.symm) (by rw [ha']; exact hc)
    · exact (hexcl e fun h => he (hfin.mem_toFinset.mpr h)).empty (P.t ψ)
  · rintro ⟨f⟩
    let : Fintype J.simple := Fintype.ofInjective f f.injective
    refine ⟨Finset.univ, ?_, fun e he => absurd (Finset.mem_univ e) he⟩
    rw [Finset.card_univ]
    exact (Fintype.card_le_of_injective f f.injective).trans (by simp)

end Langlands.Stabilization.Global

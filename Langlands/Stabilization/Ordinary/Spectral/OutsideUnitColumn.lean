import Langlands.Stabilization.Ordinary.Spectral.ColumnAssembly

/-! Evaluation of the discrete columns on tests extended by the outside units. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 110000

open Set Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

open LeviInputs.Level DiscreteInduction AdelicDiscrete
attribute [local instance] OrbitRows.rep GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe d r p v w u z k m l
variable {F : Type} [Field F] [NumberField F] {A : OrbitRows.{d,r,p,v,w} F}
    {H : A.Induction} {E : OrbitMeasure.Extension H.parts}
    {t : ℝ} {G : GlobalLabels.{u} A.families t}
    {J : Type z} {B : Diagram.{u,z} F J} {P : Diagram.Parameters.{u,z,k} B}
    {C : Diagram.Parameters.Characters.{u,z,k,m} P} {i : J}
    {Z : Type l} {e : (G.labels A.levi).Label ↪ Z}
    (Q : C.SphericalPairs i (G.labels A.levi) (targetLabels E G) e)

/-- A level test detecting one label within one infinitesimal character.
The pair sets may include coordinates outside the ordinary support. -/
structure UnitTest (M : (B.site i).data.Level) (y : A.Label) where
  ν : P.Ω i
  test : M.Tests
  same : ∀ c x, x ∈ Q.pairs y c → x.1 = ν
  distinct : ∀ c c' x, x ∈ Q.pairs y c → x ∈ Q.pairs y c' → c = c'
  one : ∀ ρ c, ⟨ν,ρ⟩ ∈ Q.pairs y c → (C.rep i t ν).chars.eval (extend M test) ρ = 1
  zero : ∀ ρ, (∀ c, ⟨ν,ρ⟩ ∉ Q.pairs y c) → (C.rep i t ν).chars.eval (extend M test) ρ = 0

/-- The data at this level consist of retained proper classes and one
principal datum precisely in the quasisplit case. -/
structure Retained (A : OrbitRows.{d,r,p,v,w} F) (B : Diagram.{u,z} F J) (i : J) where
  proper : Finset (ProperClass (B.site i).S)
  data : ↥proper ⊕ PLift (B.site i).S.G.toMultipleGroup.IsQuasiSplit ≃ A.Datum
  weight : ∀ c, A.weight (data (.inl c)) = ((B.site i).S.iota c.val.val : ℂ)
  principal : ∀ h, A.weight (data (.inr h)) = 1

namespace UnitTest

variable {Q} {M : (B.site i).data.Level} {y : A.Label} (T : UnitTest Q M y)

abbrev value := extend M T.test

theorem pair_sum (hl : C.Lower i t T.ν) (hc : C.Compatible) :
    HasSum (Q.pair y) (P.endoscopicSlice i id T.ν t T.value) := by
  let f : (C.rep i t T.ν).Index → C.Coordinates i t := fun ρ => ⟨T.ν,ρ⟩
  have hf : Function.Injective f := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have he : ∀ a : Σ c, ↥(Q.pairs y c), ∃ ρ, f ρ = a.2.val := by
    rintro ⟨c,⟨⟨μ,ρ⟩,hx⟩⟩
    have hm : μ = T.ν := T.same c _ hx
    subst μ
    exact ⟨ρ,rfl⟩
  choose g hg using he
  have hi : Function.Injective g := by
    rintro ⟨c,x⟩ ⟨c',x'⟩ h
    have hv : x.val = x'.val := (hg _).symm.trans ((congrArg f h).trans (hg _))
    have hs := T.distinct c c' x.val x.property (hv.symm ▸ x'.property)
    subst c'
    exact congrArg (Sigma.mk c) (Subtype.ext hv)
  let a := fun ρ => C.assembled ρ * (C.rep i t T.ν).chars.eval T.value ρ
  have hz : ∀ ρ, ρ ∉ range g → a ρ = 0 := by
    intro ρ hn
    refine mul_eq_zero_of_right _ (T.zero ρ fun c h => hn ?_)
    exact ⟨⟨c,f ρ,h⟩,hf (hg _)⟩
  have ha := (hi.hasSum_iff (f := a) hz).mpr (hl.assembled_expansion hc T.value)
  have hb : HasSum (fun x : Σ c, ↥(Q.pairs y c) => C.discrete i t x.2.val)
      (P.endoscopicSlice i id T.ν t T.value) := by
    refine ha.congr_fun fun x => ?_
    have hx : f (g x) ∈ Q.pairs y x.1 := (hg x).symm ▸ x.2.property
    symm
    change C.assembled (g x) * (C.rep i t T.ν).chars.eval (extend M T.test) (g x) = _
    rw [T.one _ _ hx, mul_one]
    exact congrArg (C.discrete i t) (hg x)
  exact hb.sigma fun c => (hb.summable.sigma_factor c).hasSum

variable (R : Retained A B i)

/-- Local stable column expansions on each retained datum and the
vanishing of the transfer map on omitted classes. -/
structure Matches : Prop where
  outside : ∀ c ∉ R.proper, (B.link i c).valid.transferMap T.value = 0
  proper : ∀ c : ↥R.proper, let j := R.data (.inl c)
    HasSum (fun φ => H.disc j φ * (A.matrix j).factor φ y)
      (P.auxiliarySlice i id T.ν t c.val ((B.link i c.val).valid.representative T.value))
  principal : ∀ h, let j := R.data (.inr h)
    HasSum (fun φ => H.disc j φ * (A.matrix j).factor φ y)
      (P.residualSlice i id T.ν t T.value)

variable {T R}

theorem Matches.proper_sum (h : T.Matches R) :
    (∑ c : ↥R.proper, A.weight (R.data (.inl c)) *
      (A.matrix (R.data (.inl c))).column (H.disc (R.data (.inl c))) y) =
      P.properSlice i id T.ν t T.value := by
  let a := B.term i (P.auxiliarySlice i id T.ν t) T.value
  change _ = ∑' c, a c
  have hz : ∀ c ∉ R.proper, a c = 0 := by
    intro c hn
    exact B.term_zero i _ _ c (fun hc => (B.mem_active i T.value c).mp hc (h.outside c hn))
  rw [tsum_eq_sum hz, ← Finset.sum_attach R.proper]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [R.weight]
  exact congrArg (((B.site i).S.iota c.val.val : ℂ) * ·) (h.proper c).tsum_eq

theorem Matches.evaluation (h : T.Matches R) :
    H.discrete y = P.endoscopicSlice i id T.ν t T.value := by
  let := Fintype.ofFinite (PLift (B.site i).S.G.toMultipleGroup.IsQuasiSplit)
  rw [discrete, ← finsum_comp_equiv R.data, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    h.proper_sum, Diagram.Parameters.endoscopicSlice, LinearMap.add_apply]
  refine congrArg (_ + ·) ?_
  by_cases hq : (B.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [ite_eq_left hq, Finset.sum_eq_single (⟨hq⟩ : PLift _), R.principal, one_mul]
    · exact (h.principal ⟨hq⟩).tsum_eq
    · exact fun b _ hb => (hb (Subsingleton.elim _ _)).elim
    · simp
  · have : IsEmpty (PLift (B.site i).S.G.toMultipleGroup.IsQuasiSplit) :=
      ⟨fun q => hq q.down⟩
    simp [hq]

theorem Matches.diagonal (h : T.Matches R) (hl : C.Lower i t T.ν) (hc : C.Compatible) :
    H.discrete y = ∑' c, Q.pair y c :=
  h.evaluation.trans (T.pair_sum hl hc).tsum_eq.symm

end UnitTest
end Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

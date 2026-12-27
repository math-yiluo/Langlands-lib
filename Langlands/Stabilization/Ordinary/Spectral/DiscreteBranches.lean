import Langlands.Stabilization.Ordinary.Spectral.OutsideUnitColumn

/-! Outside stable coefficients on proper and principal branches of the discrete column. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 120000

open Set Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

open LeviInputs.Level DiscreteInduction
attribute [local instance] OrbitRows.rep GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

/-- Partition the contributing adelic indices by local stable label.
Only rows detected by this column need a coefficient identification. -/
structure ColumnFibres {X Y : Type*} (b d : X → ℂ) (β δ : Y → ℂ) where
  fibre : Y → Set X
  distinct : ∀ φ ψ x, x ∈ fibre φ → x ∈ fibre ψ → φ = ψ
  outside : ∀ x, (∀ φ, x ∉ fibre φ) → b x = 0 ∨ d x = 0
  factor : ∀ φ x, x ∈ fibre φ → d x = δ φ
  coefficient : ∀ φ, δ φ ≠ 0 → β φ = ∑' x : ↥(fibre φ), b x.val

theorem ColumnFibres.sum {X Y : Type*} {b d : X → ℂ} {β δ : Y → ℂ}
    (D : ColumnFibres b d β δ) {s : ℂ} (h : HasSum (fun x => b x * d x) s) :
    HasSum (fun φ => β φ * δ φ) s := by
  let f : (Σ φ, ↥(D.fibre φ)) → X := fun a => a.2.val
  have hf : Function.Injective f := by
    rintro ⟨φ,x⟩ ⟨ψ,y⟩ (he : x.val = y.val)
    have hi := D.distinct φ ψ x.val x.property (he.symm ▸ y.property)
    subst ψ
    exact congrArg (Sigma.mk φ) (Subtype.ext he)
  have hz : ∀ x, x ∉ range f → b x * d x = 0 :=
    fun x hn => mul_eq_zero.mpr (D.outside x fun φ hx => hn ⟨⟨φ,x,hx⟩,rfl⟩)
  have hs := (hf.hasSum_iff (f := fun x => b x * d x) hz).mpr h
  refine hs.sigma fun φ => ?_
  have ha := hs.summable.sigma_factor φ
  apply ha.hasSum_iff.mpr
  change (∑' x : ↥(D.fibre φ), b x.val * d x.val) = _
  by_cases hh : δ φ = 0
  · simp [fun x : ↥(D.fibre φ) => D.factor φ x.val x.property, hh]
  rw [D.coefficient φ hh, ← tsum_mul_right]
  exact tsum_congr fun x => congrArg (b x.val * ·) (D.factor φ x.val x.property)

namespace UnitTest

universe d r p v w u z k m l
variable {F : Type} [Field F] [NumberField F] {A : OrbitRows.{d,r,p,v,w} F}
    {H : A.Induction} {E : OrbitMeasure.Extension H.parts}
    {t : ℝ} {G : GlobalLabels.{u} A.families t}
    {J : Type z} {B : Diagram.{u,z} F J} {P : Diagram.Parameters.{u,z,k} B}
    {C : Diagram.Parameters.Characters.{u,z,k,m} P} {i : J}
    {Z : Type l} {e : (G.labels A.levi).Label ↪ Z}
    {Q : C.SphericalPairs i (G.labels A.levi) (targetLabels E G) e}
    {M : (B.site i).data.Level} {y : A.Label} (T : UnitTest Q M y)

/-- Restrict a global transfer row to the coordinates with target label `y`. -/
def restrictRow (a : (C.rep i t T.ν).Index → ℂ) : ℂ :=
  ∑' ρ, if ∃ c, ⟨T.ν,ρ⟩ ∈ Q.pairs y c then a ρ else 0

theorem restrictRow_eq {a : (C.rep i t T.ν).Index → ℂ} {s : ℂ}
    (h : HasSum (fun ρ => a ρ * (C.rep i t T.ν).chars.eval T.value ρ) s) :
    T.restrictRow a = s := by
  refine (h.congr_fun fun ρ => ?_).tsum_eq
  by_cases hx : ∃ c, ⟨T.ν,ρ⟩ ∈ Q.pairs y c
  · rw [ite_eq_left hx]
    obtain ⟨c,hc⟩ := hx
    rw [value, T.one ρ c hc, mul_one]
  · rw [ite_eq_right hx, value, T.zero ρ (not_exists.mp hx), mul_zero]

variable (c : ProperClass (B.site i).S)

abbrev Above := {μ // P.push i c μ = T.ν}

abbrev ChildIndex := Σ μ : T.Above c, ↥(C.child i t c μ.val).stable

def childCoeff (x : T.ChildIndex c) : ℂ := (C.child i t c x.1.val).coeff x.2.val

def childRow (x : T.ChildIndex c) : ℂ :=
  T.restrictRow (C.factor c x.1.val x.2)

theorem child_sum (hl : C.Lower i t T.ν) (hc : C.Compatible)
    (hf : Finite (T.Above c)) :
    HasSum (fun x => T.childCoeff c x * T.childRow c x)
      (P.auxiliarySlice i id T.ν t c ((B.link i c).valid.representative T.value)) := by
  let x := (B.link i c).valid.representative T.value
  have ha : ∀ μ : T.Above c,
      HasSum (fun φ => T.childCoeff c ⟨μ,φ⟩ * T.childRow c ⟨μ,φ⟩)
        (P.residualSlice (B.next i c) id μ.val (t + (B.link i c).shift) x) := by
    intro μ
    obtain ⟨h₁,h₂⟩ := hl c μ.val μ.property
    refine ((C.child i t c μ.val).stable_expansion h₁ h₂ x).congr_fun fun φ => ?_
    exact congrArg ((C.child i t c μ.val).coeff φ.val * ·)
      (T.restrictRow_eq (C.factor_expansion hc c μ.val μ.property φ T.value))
  refine (P.auxiliarySlice_hasSum i id T.ν t c x).sigma_of_hasSum ha (Summable.of_norm ?_)
  let _ : Fintype {μ // id (P.push i c μ) = T.ν} := Fintype.ofFinite (T.Above c)
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun μ => (ha μ).summable.norm, (hasSum_fintype _).summable⟩

variable (hq : (B.site i).S.G.toMultipleGroup.IsQuasiSplit)

def principalRow (φ : (C.basis i hq t T.ν).Index) : ℂ :=
  T.restrictRow ((C.basis i hq t T.ν).delta (C.rep i t T.ν) φ)

theorem principal_sum (hl : C.Lower i t T.ν) (hc : C.Compatible) :
    HasSum (fun φ => (C.basis i hq t T.ν).coeff φ * T.principalRow hq φ)
      (P.residualSlice i id T.ν t T.value) := by
  let D := C.basis i hq t T.ν
  refine (D.expansion (hl.factors hc hq) T.value).congr_fun fun φ => ?_
  exact congrArg (D.coeff φ * ·) (T.restrictRow_eq (D.delta_expansion (C.rep i t T.ν)
    (hc.forward i hq t T.ν) φ T.value))

variable (R : Retained A B i)

/-- The level coefficients are sums over outside fibres and the
restricted rows give the level transfer factors. -/
structure Branches where
  outside : ∀ c ∉ R.proper, (B.link i c).valid.transferMap T.value = 0
  finite : ∀ c ∈ R.proper, Finite (T.Above c)
  proper : ∀ c : ↥R.proper, let j := R.data (.inl c)
    ColumnFibres (T.childCoeff c.val) (T.childRow c.val) (H.disc j)
      (fun φ => (A.matrix j).factor φ y)
  principal : ∀ h, let j := R.data (.inr h)
    ColumnFibres (C.basis i h.down t T.ν).coeff (T.principalRow h.down) (H.disc j)
      (fun φ => (A.matrix j).factor φ y)

variable {T R}

theorem Branches.matching (D : T.Branches R) (hl : C.Lower i t T.ν) (hc : C.Compatible) :
    T.Matches R where
  outside := D.outside
  proper c := (D.proper c).sum (T.child_sum c.val hl hc (D.finite c.val c.property))
  principal h := (D.principal h).sum (T.principal_sum h.down hl hc)

theorem Branches.diagonal (D : T.Branches R) (hl : C.Lower i t T.ν) (hc : C.Compatible) :
    H.discrete y = ∑' c, Q.pair y c :=
  (D.matching hl hc).diagonal hl hc

end UnitTest
end Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.CoTempered.InitialJacquetProof
import Langlands.Endoscopy.CoTempered.InitialSignProof
import Langlands.Endoscopy.CoTempered.InitialZetaProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure
open Filter
open scoped _root_.Topology

universe u g r i o w t v k e a b
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
  {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
  {T : StarKeyData X.D B p} (R : StarCaseRealization X T)

private theorem moveValue {M N : StarMember.{g,r,i,o}} {j : Option M.J} {l : Option N.J}
    (h : M = N) (hj : HEq j l) : M.value j = N.value l := by
  subst N
  rw [eq_of_heq hj]

local notation "Y" => fieldData X.D.factors.F X.D.factors.E
local notation "qE" => (PadicField.TopologicalData.residueCardinality Y : ℝ)

include R in
theorem checkScalar (Z : W → Multiset ℂ)
    (hspec : ∀ c d, (c,d) ∈ X.φ₀ → (∀ z ∈ Z c, ‖z‖ = 1) ∧
      (Z c).map (·⁻¹) = Z c ∧ (Z c).count 1 = if c = X.block then 1 else 0)
    (hratio : X.D.factors.ratio =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s => (X.φ₀.map fun z => zetaBlock qE (Z z.1) X.D.b z.2 s).prod)
    (hsame : B.C.goodType (B.P x).group (p.gl T.j) →
      initialSign X.φ₀ X.block X.D.b =
        if Even X.D.b then X.D.ambientValue else X.D.ambientValue / X.D.residualValue) :
    X.D.Equation := by
  have hn : 0 < X.D.b := X.D.factors.b.property
  obtain ⟨f, hf, hf₀, he⟩ := initialSign_extension initialZeta X.φ₀ X.block X.D.b qE Z hn
    (Y).one_lt_residueCardinality_real (fun z hz => ⟨R.length_pos hz, hspec _ _ hz⟩)
  refine ⟨f, hf, hf₀.trans ?_, hratio.trans he⟩
  by_cases hg : B.C.goodType (B.P x).group (p.gl T.j)
  · exact hsame hg
  have hamb : X.D.ambientValue = 1 := by
    have h := moveValue (j := X.D.su) (l := starGenerator p T.j) T.ambient T.su
    rw [StarData.ambientValue, h]
    simp [starGenerator, hg, StarMember.value]
  rw [initialSign_other _ _ _ (fun d hd h => hg ((R.parity d hd).mpr h)), hamb]
  split
  · rfl
  next hn =>
    rw [StarData.residualValue, T.oddOther (Nat.not_even_iff_odd.mp hn) hg]
    simp [StarMember.value]

theorem checkSameType (S : DerivativeSystem.{w,e} W) (hS : S.Criterion)
    (M : Setting.{w,e,b} S) (hM : M.Inputs)
    (hφ : M.φ₀ = X.φ₀) (hb : M.b = X.block) (hn : M.n = X.D.b)
    (π : M.Summand) (hπ : M.IsHNT π) (hp : M.p π M.b M.n = X.D.ambientValue)
    (hr : ¬Even M.n → ∃ σ' : S.Rep,
      S.param σ' = M.φ₀ + Multiset.replicate 2 (M.b,1) ∧
      ((M.b,1) ∈ M.φ₀ → S.gen σ' M.b 1 = S.gen (M.dual π) M.b 1) ∧
      ((M.b,1) ∉ M.φ₀ → S.gen σ' M.b 1 = S.gen (M.dual π) M.b M.initialTop) ∧
      X.D.residualValue = if Even ((S.param σ').count (M.b,1)) then
        -S.gen σ' M.b 1 else S.gen σ' M.b 1)
    {U : Type a} (q₀ p₀ : U) (A : Module.End ℕ (U →₀ ℕ))
    (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) :
    letI := (Y).topology
    ∀ C : ClassicalParabolics X.D.factors.E.field X.D.G₀,
      IsAlmostSupercuspidal C X.D.π₀ →
      InitialJacquetInputs Y C X.D.π₀ X.dim S M.σ₀ q₀ p₀ A D D' →
      initialSign X.φ₀ X.block X.D.b =
        if Even X.D.b then X.D.ambientValue else X.D.ambientValue / X.D.residualValue := by
  let := (Y).topology
  intro C ha hJ
  have hI := M.initialBlocks_of_almost Y C X.D.π₀ ha hJ
  rw [← hφ, ← hb, ← hn, M.initialSign_eq hS hM hI π hπ, hp]
  split
  · rfl
  next h =>
    obtain ⟨σ', hparam, h1, h0, hτ⟩ := hr h
    rw [M.initialResidual_of_intermediate π σ' _ hparam h1 h0 hτ]

end Langlands.Endoscopy.CoTempered

import Langlands.Endoscopy.CoTempered.Initial.Scalar
import Langlands.Endoscopy.CoTempered.InitialRatioProof
import Langlands.Endoscopy.CoTempered.InitialLambdaProof
import Langlands.Endoscopy.CoTempered.InitialPairProof
import Langlands.Endoscopy.Parameter.WeilSpectrum
import Langlands.Endoscopy.ECR.AubertDerivative
import Langlands.Endoscopy.ECR.PairRestriction

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k e a l

variable {W : Type w}

section
variable [DecidableEq W] {F : StarFactors.{u}} {φ₀ : Multiset (W × ℕ)}

structure InitialWeilData (H : InitialFactorData F φ₀) (b : W) where
  σ : LRep nonarchimedean (weilSubgroup F.F F.E) F.h
  tau : H.τ = match F.lift with
    | none => σ
    | some s => s.conjugateL σ
  trivial : ∀ x : SL₂, σ.val (1,x) = 1
  temp : TemperedL σ
  dual : IsConjugateSelfDual (match F.lift with
    | none => ConjugationData.untwisted _
    | some s => s.lData) σ.val
  simple : (matrixObject (σ.val.comp (MonoidHom.inl (weilSubgroup F.F F.E) SL₂))).IsIrreducible
  block : ∀ c d, (c,d) ∈ φ₀ → TemperedL (H.ρ c) ∧
    IsConjugateSelfDual (match F.lift with
      | none => ConjugationData.untwisted _
      | some s => s.lData) (H.ρ c).val ∧
    (matrixObject ((H.ρ c).val.comp (MonoidHom.inl (weilSubgroup F.F F.E) SL₂))).IsIrreducible ∧
    ((∃ (A : Matrix (Fin (H.m c)) (Fin F.h) ℂ) (B : Matrix (Fin F.h) (Fin (H.m c)) ℂ),
        A * B = 1 ∧ B * A = 1 ∧
          ∀ w : weilSubgroup F.F F.E, A * (σ.val (w,1)).val = ((H.ρ c).val (w,1)).val * A)
        ↔ c = b)

theorem spectrum_checked (hs : WeilSpectrumStatement.{u,u}) {b : W}
    {H : InitialFactorData F φ₀} (Y : InitialWeilData H b) {c : W} {d : ℕ} (hd : (c,d) ∈ φ₀) :
    (∀ z ∈ H.spectrum c, ‖z‖ = 1) ∧ (H.spectrum c).map (·⁻¹) = H.spectrum c ∧
      (H.spectrum c).count 1 = if c = b then 1 else 0 := by
  obtain ⟨ht,hd',hi,he⟩ := Y.block _ _ hd
  have h := hs F.F F.E F.lift Y.σ (H.ρ c) Y.trivial (H.second c) Y.temp ht
  have hy := Y.dual
  rw [InitialFactorData.spectrum, Y.tau]
  cases hl : F.lift <;> rw [hl] at h hy hd' <;>
    obtain ⟨hu,hv,hc⟩ := h hy hd' <;>
    exact ⟨hu,hv,(hc Y.simple hi).trans (if_congr he rfl rfl)⟩

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
  {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}

theorem checkWithFactors (R : StarCaseRealization X T)
    (hT : TensorBlocksStatement.{u}) (hB : BlockGammaStatement.{u,u}) (hs : WeilSpectrumStatement.{u,u})
    (hL : BlockLambdaStatement.{u})
    (H : InitialFactorData X.D.factors X.φ₀) (Y : InitialWeilData H X.block)
    (hodd : ∀ b d, (b, 1) ∈ X.φ₀ → (b,d) ∈ X.φ₀ → Odd d)
    (hsame : B.C.goodType (B.P x).group (p.gl T.j) →
      initialSign X.φ₀ X.block X.D.b =
        if Even X.D.b then X.D.ambientValue else X.D.ambientValue / X.D.residualValue) :
    X.D.Equation := by
  refine checkScalar R H.spectrum (fun _ _ hd => spectrum_checked hs Y hd) ?_ hsame
  refine initialRatio_of_tensor (initialTensor_of_blocks hT hB) (initialLambda_of_blocks hL)
    _ _ H hodd ?_
  rintro ⟨c,d⟩ hd
  exact ⟨R.length_pos hd, fun z hz => fun he => by
    have ht := (spectrum_checked hs Y hd).1 z hz
    simp [he] at ht⟩

end
open ECR

variable {U : Type a} {S : DerivativeSystem.{w,e} W} {j : S.Rep ↪ U}
  {D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)} {A : Equiv.Perm U}

theorem pairRulesChecked
    (full : ∀ σ σ' b d, 3 ≤ d → (S.param σ).count (b,d) = 2 →
      S.deriv b d σ = some σ' →
      (D b d ^ 2) (Finsupp.single (j σ) 1) = Finsupp.single (j σ') 2)
    (prev : ∀ σ b d, 3 ≤ d → (S.param σ).count (b,d) = 3 → S.deriv b d σ = none →
      (D b d ^ (S.param σ).count (b,d)) (Finsupp.single (j σ) 1) = 0 ∧
      ∃ (P : PreviousDerivative (D b d) (j σ) ((S.param σ).count (b,d))) (r : S.Rep)
        (G : Module.End ℕ (U →₀ ℕ)), P.r = j r ∧ CuspidalDerivative (D b d) G ∧
        PairRestriction S j r P.A (Multiset.replicate 2 (b,d)) ∧
        PairRestriction S j r P.B (Multiset.replicate 2 (b,d-2))) :
    InitialPairRules S j D := by
  refine ⟨full, ?_⟩
  intro σ φ b d hd hp hc hz
  have hk : (S.param σ).count (b,d) = 3 := by
    rw [hp, Multiset.count_add, hc, Multiset.count_replicate_self]
  obtain ⟨hv,P,r,G,hr,hG,ha,hb⟩ := prev σ b d hd hk hz
  exact P.restrict_three hd hp hc hv hG hr ha (by rw [ite_eq_left (show 2 < d from hd)]; exact hb)

theorem pairTransport (b : W) (h : ∀ d, 3 ≤ d → AubertDerivative A (D b d) (D' b d)) (k : ℕ) :
    AubertDerivative A (pairJacquet D b k) (pairJacquet D' b k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    rw [pairJacquet,pairJacquet]
    exact AubertDerivative.comp (fun v => (h (2*k+3) (by omega)).power 2 v) ih

theorem absent_top (M : Setting.{w,e,l} S) (hS : S.Criterion) (hr : M.initialBlocks)
    (hn : Odd M.n) (ha : (M.b,1) ∉ M.φ₀) : M.initialTop = M.n := by
  have hempty (d : ℕ) (hd : (M.b,d) ∈ M.φ₀) : False := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have hodd := Nat.not_even_iff_odd.mp (fun he => (Nat.not_even_iff_odd.mpr hn)
        ((M.parity d hd).mp he))
      obtain ⟨k,hk⟩ := hodd
      by_cases h : d = 1
      · exact ha (h ▸ hd)
      exact ih (d-2) (by omega) (M.initial_predecessor hS hr _ _ (by omega) hd).1
  have hm : (M.b,M.initialTop) ∈ M.φ := mem_lengths.mp (Finset.max'_mem _ _)
  exact snd_eq_of_pair_eq ((M.mem_φ.mp hm).resolve_left (hempty _))

theorem checkResidual (M : Setting.{w,e,l} S) (hS : S.Criterion) (hI : M.Inputs)
    (hr : M.initialBlocks) (π : M.Summand) (hπ : M.IsHNT π) (hn : ¬Even M.n)
    (hP : InitialPairRules S j D)
    (ha : ∀ d, 3 ≤ d → AubertDerivative A (D M.b d) (D' M.b d))
    (res : U → S.Rep)
    (hmove : ∀ q, pairJacquet D' M.b (M.n/2) (Finsupp.single (A (j (M.dual π))) 1) =
        Finsupp.single q (2 ^ (M.n/2)) → res q = res (A (j (M.dual π))))
    (hAM : ∀ σ, S.param σ = M.φ₀ + Multiset.replicate 2 (M.b,1) →
      (∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
        (S.param σ).count (c,d) ≤ 1 ∧ S.deriv c d σ = none) →
      (M.b,1) ∈ S.param σ →
      S.gen (res (A (j σ))) M.b 1 =
        if Even ((S.param σ).count (M.b,1)) then -S.gen σ M.b 1 else S.gen σ M.b 1) :
    S.gen (res (A (j (M.dual π)))) M.b 1 = M.initialResidual π := by
  have hn' := Nat.not_even_iff_odd.mp hn
  obtain ⟨σ',hJ,hp,ho,hg,hr'⟩ := initialPair S j D hS hP M hI hr π hπ hn'
  have hJac := ((pairTransport M.b ha (M.n/2)).power_single_iff 1 (j (M.dual π)) (j σ')
    (2 ^ (M.n/2)))
  rw [pow_one, pow_one] at hJac
  have hres := hmove _ (hJac.mp hJ)
  apply M.initialResidual_of_intermediate π σ' _ hp (ho M.b 1)
  · intro he
    rw [absent_top M hS hr hn' he]
    exact hg he
  · rw [← hres]
    exact hAM σ' hp hr' (by rw [hp]; simp)

end Langlands.Endoscopy.CoTempered

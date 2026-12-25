import Langlands.Endoscopy.Tempered.SectionPairingStatement
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.Classification.LeviSignedTrace
import Langlands.Representation.Induction.CompactLocalSection
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Twist.SmoothProof

/-! # Recovering the paired extension from an action on sections

A section with a prescribed value at the identity exists for every smooth coefficient
representation. Evaluating `T_h T_k f = T_{hk} f` at the identity for such a section turns
the covariance of the normalized values into the multiplication law `A_{hk} = A_h A_k` on the
coefficient space. For the signed block presentations the covariance comes from naturality and
composition of the normalized operators on translates. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Induction Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable

universe k g r u v w i o a

/-- If a finite group acts on smooth sections by operators whose values at the identity are
`A_h N_h(f)`, with normalized values covariant in the sense `N_h(T_k f) = A_k N_{hk}(f)`, then
the coefficient automorphisms `A_h` form a representation, and each of them is a
`FinitePairedAction` with the trivial character. -/
theorem sectionAction {H : Type k} [Group H] [Finite H]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] (P : Subgroup G)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V)
    (hσ : IsSmooth σ) (A : H → V ≃ₗ[ℂ] V) (T : Representation ℂ H (SmoothFunctions P σ))
    (N : H → SmoothFunctions P σ → V)
    (hT : ∀ h f, (T h f).1.1 1 = A h (N h f))
    (hN : ∀ h h' f, N h (T h' f) = A h' (N (h * h') f)) :
    (∃ ρ : Representation ℂ H V, ∀ h, ρ h = (A h).toLinearMap) ∧
      ∀ h, Nonempty (FinitePairedAction.{r,k} (A h).toLinearMap) := by
  have hm (h h' : H) (v : V) : A (h * h') v = A h (A h' v) := by
    let f₀ := (compactLocalSection P σ hσ 1 (A (h * h') v) Set.univ isOpen_univ trivial).val
    have hf₀ : f₀.1.1 1 = A (h * h') v :=
      compactLocalSection_apply P σ hσ 1 _ Set.univ isOpen_univ trivial
    let f := T (h * h')⁻¹ f₀
    have hf : T (h * h') f = f₀ := by
      unfold f
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hv : N (h * h') f = v := by
      apply (A (h * h')).injective
      rw [← hT, hf, hf₀]
    calc
      A (h * h') v = (T (h * h') f).1.1 1 := by rw [hf, hf₀]
      _ = A h (A h' v) := by rw [map_mul, Module.End.mul_apply, hT, hN, hv]
  let ρ : Representation ℂ H V :=
    { toFun := fun h => (A h).toLinearMap
      map_one' := LinearMap.ext fun v => by
        apply (A 1).injective
        change A 1 (A 1 v) = A 1 v
        rw [← hm, one_mul]
      map_mul' := fun h h' => LinearMap.ext (hm h h') }
  refine ⟨⟨ρ,fun _ => rfl⟩,fun h => ⟨{
    W := H
    a := h
    finite := isOfFinOrder_of_finite h
    act := ρ
    pair := 1
    value := ?_ }⟩⟩
  simp [ρ]

/-- The coefficient representation of the induced sections, the inducing representation
pulled back along the parabolic projection and twisted by the half modulus, is smooth. -/
theorem smooth_coefficients {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) {x : Key K}
    (p : B.Presentation x) (c : p.Class) :
    IsSmooth (twist (R.model p).half.toMonoidHom
      ((R.linear.inducing p c).comp (R.model p).project)) :=
  (isSmooth_twist_iff _ _ (R.model p).half.isOpen_ker).mpr
    (isSmooth_comp _ (R.model p).contProject (R.inducing_admissible p c).1)

/-- An action of `p.Normalizer` agreeing with the paired self-maps on all words is the paired
operator at every element, since every element is the image of a word. -/
theorem eq_pairedOp_of_word {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) {x : Key K}
    (p : B.Presentation x) (c : p.Class) (T : p.Normalizer →* Module.End ℂ (R.Space p c))
    (hT : ∀ u : p.Word, (R.selfMap p u c).toLinearMap = T (p.word u)) (h : p.Normalizer) :
    T h = R.pairedOp p c h :=
  congrFun (p.word_surjective.injective_comp_right
    (show (⇑T : p.Normalizer → Module.End ℂ (R.Space p c)) ∘ p.word = R.pairedOp p c ∘ p.word
      from funext fun u => (hT u).symm)) h

/-- Naturality and composition of the normalized operators on translates: the normalized
operator of `h`, evaluated at the identity on the paired operator of `h'` applied to `f`, is
the extension of `h'` applied to the normalized operator of `hh'` evaluated at the identity. -/
theorem normalized_pairedOp {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) {x : Key K}
    (p : B.Presentation x) (c : p.Class) (L : R.Translates p c) (hN : L.Natural)
    (hC : L.Composes) (h h' : p.Normalizer) (f : R.Space p c) :
    (R.normalized p h.2 c (R.pairedOp p c h' f)).1.1 1 =
      (R.extension p h'.2 (Multiplicative.toAdd h'.1) c).toLinearEquiv
        ((R.normalized p (h * h').2 c f).1.1 1) :=
  (hN h.2 h'.2 (R.extension p h'.2 (Multiplicative.toAdd h'.1) c) (R.normalized p h'.2 c f) 1).trans
    (congrArg (R.extension p h'.2 (Multiplicative.toAdd h'.1) c) (hC h.2 h'.2 f 1).symm)

/-- The signed block assertion of `SectionPairingStatement`, obtained from `sectionAction`
applied to the given action on the sections of the induced representation. -/
theorem signedSectionPairing {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) {x : Key K}
    [NonarchimedeanGroup (B.group x).X] (p : B.Presentation x) (c : p.Class)
    (hL : ∃ L : R.Translates p c, L.Natural ∧ L.Composes)
    (hT : ∃ ρ : p.Normalizer →* Module.End ℂ (R.Space p c),
      ∀ u : p.Word, (R.selfMap p u c).toLinearMap = ρ (p.word u)) :
    R.ExtensionMultiplicative p c ∧
      ∀ u : p.Word, Nonempty (FinitePairedAction.{r,i} (R.op p u c).extension.toLinearMap) := by
  obtain ⟨L, hN, hC⟩ := hL
  obtain ⟨T, hT⟩ := hT
  have ht := eq_pairedOp_of_word R p c T hT
  let A := fun h : p.Normalizer =>
    (R.extension p h.2 (Multiplicative.toAdd h.1) c).toLinearEquiv
  let N := fun (h : p.Normalizer) (f : R.Space p c) => (R.normalized p h.2 c f).1.1 1
  have ht' (h : p.Normalizer) (f : R.Space p c) : (T h f).1.1 1 = A h (N h f) :=
    (congrArg (fun F : Module.End ℂ (R.Space p c) => (F f).1.1 1) (ht h)).trans
      (R.pairedOp_apply p c h f 1)
  have hn (h h' : p.Normalizer) (f : R.Space p c) : N h (T h' f) = A h' (N (h * h') f) :=
    (congrArg (fun F : Module.End ℂ (R.Space p c) => N h (F f)) (ht h')).trans
      (normalized_pairedOp R p c L hN hC h h' f)
  obtain ⟨⟨ρ, hρ⟩, hfin⟩ :=
    sectionAction (R.model p).P _ (smooth_coefficients R p c) A T N ht' hn
  refine ⟨?_, fun u => hfin (p.word u)⟩
  intro a a' w w' v
  have h := map_mul ρ (Multiplicative.ofAdd a, w) (Multiplicative.ofAdd a', w')
  rw [hρ, hρ, hρ] at h
  exact LinearMap.congr_fun h v

/-- `SectionPairingStatement`: the general smooth assertion is `sectionAction` and the signed
block assertion is `signedSectionPairing`. -/
theorem sectionPairing : SectionPairingStatement.{k,g,r,u,v,w,i,o,a} := by
  refine ⟨@sectionAction.{k,g,r}, ?_⟩
  intro W _ _ K B D R x _ p c
  exact signedSectionPairing R p c

end Langlands.Endoscopy.Tempered

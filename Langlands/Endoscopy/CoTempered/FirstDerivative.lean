import Langlands.Endoscopy.CoTempered.StarCases
import Langlands.Endoscopy.CoTempered.AlmostSupercuspidal
import Langlands.AllField.Group.GL.NormalizedCharacter

/-! # The first derivative witness of AGIKMS Lemma 7.2.3

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, proof of Lemma 7.2.3, p. 125,
with Definition C.2.1, Lemma C.2.3, Theorem C.4.3 and Casselman's criterion. A co-tempered
representation that is not almost supercuspidal yields a block `ρ ⊠ S_l`, `l ≥ 2`, of the
tempered dual whose first derivative is nonzero.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped NNReal Classical

universe u g r i o w v

/-- The input of `StarChainStatement`: a block of length at least two whose full derivative
is nonzero when it has multiplicity one. -/
def FirstDerivativeWitness {W : Type w} [DecidableEq W] (S : DerivativeSystem.{w,v} W)
    (σ : S.Rep) : Prop :=
  ∃ ρ l, 2 ≤ l ∧ (ρ, l) ∈ S.param σ ∧ ((S.param σ).count (ρ, l) = 1 → S.deriv ρ l σ ≠ none)

section Twist
variable {E : Type u} [Field E]

/-- `ρ ≅ ρ₀ ⊗ |det|_E^s` for the normalized absolute value of `T`. -/
def IsDetTwist (T : LocalFieldData E) {k : ℕ} {V V₀ : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₀] [Module ℂ V₀] (ρ : Representation ℂ (GeneralLinear k E) V)
    (ρ₀ : Representation ℂ (GeneralLinear k E) V₀) (s : ℝ) : Prop :=
  ∃ e : V₀ ≃ₗ[ℂ] V, ∀ g v,
    ρ g (e v) = ((((T.determinantNorm k g : ℝ≥0) : ℝ) ^ s : ℝ) : ℂ) • e (ρ₀ g v)

end Twist

section Occurrence
variable {E : Type u} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- `ρ₀ ⊗ |det|^s ⊗ τ` occurs in the Jacquet module of `π` along `L`, for some unitarizable
irreducible supercuspidal `ρ₀` satisfying `A`. -/
def ClassicalLevi.OccursTwist {P : Subgroup G} (L : ClassicalLevi E P) (T : LocalFieldData E)
    (π : SmoothRep.{0,g,r} ℂ G) (A : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k E) → Prop)
    (s : ℝ) : Prop :=
  ∃ (ρ ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k E)) (τ : SmoothRep.{0,g,r} ℂ L.H),
    ρ₀.IsIrreducible ∧ GeneralLinear.IsSupercuspidal ρ₀.representation ∧
    IsUnitarizable ρ₀.representation ∧ A ρ₀ ∧
    IsDetTwist T ρ.representation ρ₀.representation s ∧ L.Occurs π ρ τ

/-- `ClassicalLevi.OccursTwist` along some maximal proper parabolic of `C`. -/
def ClassicalParabolics.OccursTwist (C : ClassicalParabolics E G) (T : LocalFieldData E)
    (π : SmoothRep.{0,g,r} ℂ G)
    (A : ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop) (s : ℝ) : Prop :=
  ∃ P, ∃ h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P,
    (C.levi P h).OccursTwist T π (A (C.levi P h).k) s

end Occurrence

/-- The tempered dual `σ` of `π₀` realized on the group `G₀`, with the inputs of the proof of
Lemma 7.2.3. `attached b k ρ₀` says that `ρ₀` is the unitary supercuspidal representation of
`GL_k(E)` attached to the Weil class `b`.

* `twist`: an irreducible supercuspidal of `GL_k(E)` is `ρ₀ ⊗ |det|^s` with `ρ₀` unitarizable;
* `aubert`: Lemma C.2.3 with `π₀ = σ̂`; `ᶜ(ρ₀|·|^s)^∨ = ᶜρ₀^∨|·|^{-s}`;
* `casselman`: Casselman's criterion for the tempered `σ`;
* `goodParity`: the supercuspidal support of `σ` is that of the good-parity parameter `φ₀`;
* `support`: Theorem C.4.3, first claim;
* `deriv`: at multiplicity one, `S.deriv` is the first derivative `D_{ρ|·|^x}` of
  Definition C.2.1. -/
structure FirstWitnessRealization {W : Type w} (X : StarCaseData.{u,g,r,i,o,w} W)
    (E : Type u) [Field E] [TopologicalSpace E] (C : ClassicalParabolics E X.D.G₀)
    [DecidableEq W] (S : DerivativeSystem.{w,v} W) (σ : S.Rep) where
  T : LocalFieldData E
  rep : SmoothRep.{0,g,r} ℂ X.D.G₀
  param : S.param σ = X.φ₀
  attached : W → ∀ k, SmoothRep.{0,u,r} ℂ (GeneralLinear k E) → Prop
  twist : ∀ k, 0 < k → ∀ ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear k E), ρ.IsIrreducible →
    GeneralLinear.IsSupercuspidal ρ.representation →
    ∃ (ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear k E)) (s : ℝ), ρ₀.IsIrreducible ∧
      GeneralLinear.IsSupercuspidal ρ₀.representation ∧ IsUnitarizable ρ₀.representation ∧
      IsDetTwist T ρ.representation ρ₀.representation s
  aubert : ∀ s, C.OccursTwist T X.D.π₀ (fun _ _ => True) s →
    C.OccursTwist T rep (fun _ _ => True) (-s)
  casselman : ∀ s, C.OccursTwist T rep (fun _ _ => True) s → 0 ≤ s
  goodParity : ∀ s, C.OccursTwist T rep (fun _ _ => True) s →
    ∃ b, (∃ d, (b, d) ∈ X.φ₀) ∧ C.OccursTwist T rep (attached b) s ∧ ∃ m : ℤ, 2 * s = m
  support : ∀ b (d : ℕ), 2 ≤ d → C.OccursTwist T rep (attached b) (((d : ℝ) - 1) / 2) →
    (b, d) ∈ X.φ₀
  deriv : ∀ b d, 2 ≤ d → (b, d) ∈ S.param σ → (S.param σ).count (b, d) = 1 →
    (S.deriv b d σ ≠ none ↔ C.OccursTwist T rep (attached b) (((d : ℝ) - 1) / 2))

section
variable {E : Type u} [Field E] {k : ℕ} {V V₀ : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₀] [Module ℂ V₀]

/-- A twist by `|det|^0` is an isomorphism. -/
theorem IsDetTwist.isUnitarizable_zero {T : LocalFieldData E}
    {ρ : Representation ℂ (GeneralLinear k E) V} {ρ₀ : Representation ℂ (GeneralLinear k E) V₀}
    (h : IsDetTwist T ρ ρ₀ 0) (h₀ : IsUnitarizable ρ₀) : IsUnitarizable ρ := by
  obtain ⟨e, he⟩ := h
  let f : ρ₀.Equiv ρ := Representation.Equiv.mk e (fun g => by ext v; simp [he])
  exact (isUnitarizable_iff_of_equiv f).mp h₀

end

/-- The first derivative witness from failure of almost supercuspidality. -/
theorem firstDerivativeWitness {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
    {E : Type u} [Field E] [TopologicalSpace E] {C : ClassicalParabolics E X.D.G₀}
    {S : DerivativeSystem.{w,v} W} {σ : S.Rep} (R : FirstWitnessRealization X E C S σ)
    (h : ¬ IsAlmostSupercuspidal C X.D.π₀) : FirstDerivativeWitness S σ := by
  have hirr : X.D.π₀.IsIrreducible :=
    (X.D.inducing.packet.label X.D.inducing.occ).val.exists_eq.choose_spec.1
  simp only [IsAlmostSupercuspidal, hirr, true_and, not_forall] at h
  obtain ⟨P, hP, ρ, τ, hρ, hsc, hocc, hnu⟩ := h
  obtain ⟨ρ₀, s, hρ₀, hsc₀, hu₀, htw⟩ := R.twist _ (C.levi P hP).pos ρ hρ hsc
  have hs : s ≠ 0 := by
    rintro rfl
    exact hnu (htw.isUnitarizable_zero hu₀)
  have hπ : C.OccursTwist R.T X.D.π₀ (fun _ _ => True) s :=
    ⟨P, hP, ρ, ρ₀, τ, hρ₀, hsc₀, hu₀, trivial, htw, hocc⟩
  have hσ := R.aubert s hπ
  have hx : 0 < -s := lt_of_le_of_ne (R.casselman _ hσ) (neg_ne_zero.mpr hs).symm
  obtain ⟨b, -, hb, m, hm⟩ := R.goodParity _ hσ
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by rw [← hm]; linarith
    exact_mod_cast this
  set d : ℕ := m.toNat + 1 with hd
  have hdm : ((d : ℝ) - 1) / 2 = -s := by
    have : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      have h0 := Int.toNat_of_nonneg (show 0 ≤ m by omega)
      exact_mod_cast h0
    rw [hd]; push_cast; rw [this, ← hm]; ring
  have hd2 : 2 ≤ d := by omega
  have hb' : C.OccursTwist R.T R.rep (R.attached b) (((d : ℝ) - 1) / 2) := hdm ▸ hb
  have hmem : (b, d) ∈ S.param σ := R.param ▸ R.support b d hd2 hb'
  exact ⟨b, d, hd2, hmem, fun hc => (R.deriv b d hd2 hmem hc).mpr hb'⟩

end Langlands.Endoscopy.CoTempered

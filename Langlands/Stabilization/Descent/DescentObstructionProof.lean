import Langlands.Stabilization.Descent.DescentObstruction

/-! # Transfer sums, the finite quotient and the rational fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients TwistedElliptic DescentFibre DescentCharacterFibre
open DescentPresented DescentParameters DescentDiagram DescentSquare
open scoped RestrictedProduct Classical

/-- Dividing by a point of the fibre embeds it in the homogeneous subgroup. -/
private theorem finite_parameter_fibre {P S A W : Type} [CommGroup P] [CommGroup S] [CommGroup A]
    {X : W → Type} [∀ w, CommGroup (X w)] (p₁ : P →* S) (p₂ : P →* A) (r : ∀ w, P →* X w)
    (Z : ∀ w, Subgroup (X w)) (s : S) (a : A) [Finite (homogeneous p₁ p₂ r Z)] :
    Finite ↥(fibre p₁ p₂ r Z s a) := by
  rcases isEmpty_or_nonempty ↥(fibre p₁ p₂ r Z s a) with h | hy
  · infer_instance
  obtain ⟨y⟩ := hy
  have hdiv (x : ↥(fibre p₁ p₂ r Z s a)) : x.val / y.val ∈ homogeneous p₁ p₂ r Z := by
    simp only [homogeneous, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_iInf,
      Subgroup.mem_comap, map_div, x.property.1, x.property.2.1, y.property.1,
      y.property.2.1, div_self', true_and]
    exact fun v => (Z v).div_mem (x.property.2.2 v) (y.property.2.2 v)
  exact Finite.of_injective (fun x => (⟨_, hdiv x⟩ : homogeneous p₁ p₂ r Z))
    (fun _ _ e => Subtype.ext (div_left_inj.mp (congrArg Subtype.val e)))

/-- Finite index and the obstruction to a nonzero transfer sum in the presented chart. -/
theorem descentObstruction : DescentObstructionStatement := by
  intro annih empty roots ratio adjust gauge weyl prim orbit F _ _ X V R _ A C _ _ _ P S _ π s₀
    M σ E p hp tests hf Γ _ _ D _ _ _ T _ _ Q₁ Q₂ _ _ _ _ q₁ q₂ q₃ dual pair bounds
  -- The three tests give the first annihilator identity.
  obtain ⟨G, gG, tG, K, b, d₁, d₂, hb, hs, h₁, h₂, he₁, he₂, he₃⟩ := pair
  have htest := (tests G K T Q₁ Q₂ D.H0 b q₁ q₂ q₃ dual.toMonoidHom d₁ d₂
    hb hs h₁ h₂ he₁ he₂ he₃).1
  obtain ⟨U, gU, tU, iU, O, K', τ, ho, hk, hτ, hv, hout, hcompact⟩ := bounds
  let H := imageGroup q₁ q₂ q₃
  obtain ⟨hop, _, hind, hd⟩ := annih D.H0 H (Place F) U O K' V τ ho hk hτ hv hout hcompact
  obtain ⟨_, hcard, hann⟩ := hd R.Parameters dual (homogeneousGroup E) htest
  have hfinite : Finite (homogeneousGroup E) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact Subgroup.FiniteIndex.index_ne_zero
  let Z := fun v => (E.φ v).range
  have hfin : Finite (homogeneous E.p₁ E.p₂ E.r Z) := hfinite
  have hfibre := finite_parameter_fibre E.p₁ E.p₂ E.r Z E.s E.a
  let e : Classes M ≃ ↥(fibre E.p₁ E.p₂ E.r Z E.s E.a) :=
    Equiv.ofBijective (fun j => ⟨p j, (hf _).mp ⟨j, rfl⟩⟩) (by
      refine ⟨fun _ _ h => hp (congrArg Subtype.val h), ?_⟩
      intro z
      obtain ⟨j, hj⟩ := (hf z.val).mpr z.property
      exact ⟨j, Subtype.ext hj⟩)
  refine ⟨hop, hind, hfinite, hcard, Finite.of_equiv _ e.symm, ?_⟩
  intro _ Y target q δ hcomp hrec Δ
  let := Fintype.ofFinite (homogeneous E.p₁ E.p₂ E.r Z)
  have hn := (ratio roots E.p₁ E.p₂ E.r Z E.s E.a e dual.toMonoidHom H q δ hann hcomp).2
  -- Nonvanishing supplies both nonemptiness for recovery and triviality of the character.
  have hreal (hne : Δ ≠ 0) : Nonempty ↥(DescentEmpty.fibre target) := by
    obtain ⟨hj, hq⟩ := hn.mp hne
    obtain ⟨L, B, N, reduce, ambient, rep, _, hl, ht, hb₂, hb₃, hfirst, hgood⟩ := hrec hj
    obtain ⟨χ, hχ, _, hlift, _⟩ := empty roots ratio adjust gauge weyl prim orbit (D := D) target
      q₁ q₂ q₃ B reduce ambient rep hl ht hb₂ hb₃ hfirst E.p₁ E.p₂ E.r Z E.s E.a e
      dual.toMonoidHom q δ hann hcomp (fun _ => hgood)
    exact hlift hj fun t => (hχ t).trans ((hann q).mp hq t.val t.property)
  refine ⟨hn, hreal, ?_⟩
  intro he
  by_contra hne
  exact (not_nonempty_iff.mpr he) (hreal hne)

end Langlands.Stabilization.Descent

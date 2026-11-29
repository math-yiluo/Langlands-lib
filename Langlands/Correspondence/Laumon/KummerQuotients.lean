import Langlands.Correspondence.Laumon.GmKummerModel
import Langlands.CategoryTheory.Galois.CyclicCoverQuotients

/-!
# Connected quotients of the Kummer covers of the punctured line

Let `κ` be an algebraically closed field and `n ≥ 1` an integer prime to its characteristic. A
primitive `n`-th root of unity `ζ` of `κ` makes the Kummer cover `K_n = {u ^ n = x}` of
`𝔾_m = Spec κ[x, x⁻¹]` a `ℤ / n`-torsor, `m` acting by `u ↦ ζ ^ m u`
(`Scheme.EtaleTorsor.kummer`); so `ℤ / n` acts simply transitively on the fibre of `K_n` at the
point `x = 1` (`exists_simplyTransitive_gmKummerCover`), which has `n` points
(`card_fiber_gmKummerCover`). As `K_n` is connected, every connected finite étale cover `E` of
`𝔾_m` receiving a morphism from `K_n` is isomorphic to the Kummer cover `K_d`, where `d` is the
degree of `E`, a divisor of `n` (`exists_dvd_iso_gmKummerCover_of_hom`): both are connected
quotients of `K_n` with fibres of size `d`, and two subgroups of a cyclic group with the same
index coincide (`Langlands.CategoryTheory.Galois.nonempty_iso_of_card_fiber_eq`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois

namespace Langlands.Henniart.Laumon

variable (κ : Type u) [Field κ] [IsAlgClosed κ]

/-- `ℤ / n` acts on the Kummer cover `u ^ n = x` of `𝔾_m`, `m` acting by `u ↦ ζ ^ m u` for a
primitive `n`-th root of unity `ζ` of `κ`, simply transitively on the fibre at the point
`x = 1`. -/
theorem exists_simplyTransitive_gmKummerCover (n : ℕ) [NeZero n] (hn : ¬ ringChar κ ∣ n) :
    ∃ v : ZMod n → (gmKummerCover κ n hn ⟶ gmKummerCover κ n hn), v 0 = 𝟙 _ ∧
      (∀ a b, v (a + b) = v a ≫ v b) ∧
      ∀ x y : (Scheme.FiniteEtale.fiber (gmOnePoint κ)).obj (gmKummerCover κ n hn),
        ∃! m, (Scheme.FiniteEtale.fiber (gmOnePoint κ)).map (v m) x = y := by
  have : NeZero (n : κ) := ⟨fun h ↦ hn ((CharP.cast_eq_zero_iff κ (ringChar κ) n).mp h)⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot κ n
  let ζ := gmConstantHom κ ζ₀
  have hζ : ζ ^ n = 1 := by rw [← map_pow, hζ₀.pow_eq_one, map_one]
  have hζs : IsPrimitiveRoot ((Scheme.pointRingHom (gmOnePoint κ)).hom ζ) n :=
    hζ₀.map_of_injective (f := (Scheme.pointRingHom (gmOnePoint κ)).hom.comp (gmConstantHom κ))
      (RingHom.injective _)
  let t := Scheme.EtaleTorsor.kummer ζ hζ (gmNatCast_isUnit κ hn) (gmCoordinate_isUnit κ)
    (gmOnePoint κ) hζs
  refine ⟨fun m ↦ t.vaddHom ⟨m⟩, t.vaddHom_zero, fun a b ↦ t.vaddHom_add ⟨a⟩ ⟨b⟩, fun x y ↦ ?_⟩
  obtain ⟨m, hm, huniq⟩ := t.existsUnique_fiber_map_vaddHom (gmOnePoint κ) x y
  exact ⟨m.down, hm, fun m' hm' ↦ congrArg ULift.down (huniq ⟨m'⟩ hm')⟩

/-- The fibre of the Kummer cover `u ^ n = x` at the point `x = 1` has `n` points. -/
theorem card_fiber_gmKummerCover (n : ℕ) [NeZero n] (hn : ¬ ringChar κ ∣ n) :
    Nat.card ((Scheme.FiniteEtale.fiber (gmOnePoint κ)).obj (gmKummerCover κ n hn)) = n := by
  obtain ⟨v, -, -, hv⟩ := exists_simplyTransitive_gmKummerCover κ n hn
  have := isConnected_gmKummerCover κ n hn
  obtain ⟨x⟩ := nonempty_fiber_of_isConnected (Scheme.FiniteEtale.fiber (gmOnePoint κ))
    (gmKummerCover κ n hn)
  refine (Nat.card_congr (Equiv.ofBijective
    (fun m ↦ (Scheme.FiniteEtale.fiber (gmOnePoint κ)).map (v m) x) ⟨fun a b h ↦ ?_,
      fun y ↦ (hv x y).exists⟩)).symm.trans (Nat.card_zmod n)
  exact (hv x _).unique h rfl

/-- **Connected quotients of a Kummer cover are Kummer covers.** A connected finite étale cover
`E` of `𝔾_m` receiving a morphism from the Kummer cover `u ^ N = x` is isomorphic to the Kummer
cover `u ^ d = x` for a divisor `d` of `N`. -/
theorem exists_dvd_iso_gmKummerCover_of_hom (N : ℕ) [NeZero N] (hN : ¬ ringChar κ ∣ N)
    (E : (gmOpen κ : Scheme.{u}).FiniteEtale) (hE : IsConnected E)
    (f : gmKummerCover κ N hN ⟶ E) :
    ∃ (d : ℕ) (_ : NeZero d) (hd : ¬ ringChar κ ∣ d), d ∣ N ∧
      Nonempty (gmKummerCover κ d hd ≅ E) := by
  obtain ⟨v, hv0, hvadd, hv⟩ := exists_simplyTransitive_gmKummerCover κ N hN
  have hv' := fun x y ↦ (hv x y).exists
  have := isConnected_gmKummerCover κ N hN
  obtain ⟨x⟩ := nonempty_fiber_of_isConnected (Scheme.FiniteEtale.fiber (gmOnePoint κ))
    (gmKummerCover κ N hN)
  have hdN : Nat.card ((Scheme.FiniteEtale.fiber (gmOnePoint κ)).obj E) ∣ N := by
    have h := (cyclicCoverKernel (Scheme.FiniteEtale.fiber (gmOnePoint κ)) v hv0 hvadd f
      x).index_dvd_card
    rwa [Nat.card_zmod, index_cyclicCoverKernel hv0 hvadd hv' f x] at h
  set d := Nat.card ((Scheme.FiniteEtale.fiber (gmOnePoint κ)).obj E)
  have hd0 : NeZero d := ⟨fun h ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hdN))⟩
  have hd : ¬ ringChar κ ∣ d := fun h ↦ hN (h.trans hdN)
  obtain ⟨a, ha⟩ := hdN
  refine ⟨d, hd0, hd, ⟨a, ha⟩, ?_⟩
  have := isConnected_gmKummerCover κ d hd
  obtain ⟨e⟩ := nonempty_iso_of_card_fiber_eq hv0 hvadd hv' f
    (gmKummerCoverHom κ hN hd a (by rw [ha, mul_comm]))
    (card_fiber_gmKummerCover κ d hd).symm
  exact ⟨e.symm⟩

end Langlands.Henniart.Laumon

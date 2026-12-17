import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.Local.MonodromyProof
import Langlands.Ngo.Local.TameFactorizationProof
import Langlands.Ngo.Local.TameGeneratorProof
import Langlands.Ngo.ToralRegularPointsProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The inertia image and conductor of a generically regular cameral arc -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Langlands.Ngo.Local

/-- Restrict a rotation at an invertible level to any divisor of that level. -/
theorem ActsBy.of_dvd {K : Type u} [Field K] {σ : Inertia K} {n d : ℕ} {ζ : K}
    (hσ : ActsBy K σ n ζ) (hn : (n : K) ≠ 0) (hd : d ∣ n) :
    ActsBy K σ d (ζ ^ (n / d)) := by
  intro x hx
  have hq : ((n / d : ℕ) : K) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast (Nat.div_dvd_of_dvd hd))
  let : IsSepClosed (GeometricClosure K) := IsSepClosure.sep_closed (LaurentSeries K)
  let : NeZero ((n / d : ℕ) : GeometricClosure K) := ⟨by
    rw [← map_natCast (constantMap K)]
    exact (map_ne_zero (constantMap K)).mpr hq⟩
  obtain ⟨y, rfl⟩ := IsSepClosed.exists_pow_nat_eq x (n / d)
  have hy : y ^ n = parameter K := by rwa [← pow_mul, Nat.div_mul_cancel hd] at hx
  rw [map_pow, hσ y hy, mul_pow, map_pow]

/-- Inertia fixes the restrictions to the invariant ring. A simply transitive
Weyl orbit of lifts therefore gives the unique orbit equation for inertia. -/
private lemma freeOrbit_of_lifts {K : Type u} [Field K] {ι : Type v} {X : Type w} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
    {a : toralInvariants K P →ₐ[K] PowerSeries K}
    {x : toralAlgebra K X →ₐ[K] GeometricClosure K} (hx : IsCameralLift a x)
    (h : ∀ y, IsCameralLift a y → ∃! g : P.weylGroup, x.comp (toralAction K P g) = y) :
    HasFreeOrbit (LaurentSeries K) (toralAction K P) x := by
  intro σ
  let s : GeometricClosure K →ₐ[K] GeometricClosure K :=
    { σ.toRingHom with commutes' := inertia_constants K σ }
  have hs : IsCameralLift a (s.comp x) := by
    intro f
    change σ (x f.val) = _
    rw [hx f, σ.commutes]
  obtain ⟨g, hg, hu⟩ := h _ hs
  exact ⟨g, fun b => DFunLike.congr_fun hg.symm b,
    fun w hw => hu w (AlgHom.ext fun b => (hw b).symm)⟩

/-- A geometric lift determines tame monodromy, whose conductor can be read
from any primitive rotation at the Weyl order. -/
theorem cameralMonodromyOfRegularArc : CameralMonodromyStatement.{u, v, w, z} := by
  intro K _ _ ι _ X Y _ _ _ _ _ _ P _ b hb a ha
  obtain ⟨hW, hunit⟩ := weylOrderUnit K ι X Y P b hb
  let : IsSepClosed (GeometricClosure K) := IsSepClosure.sep_closed (LaurentSeries K)
  let aΩ := (IsScalarTower.toAlgHom K (PowerSeries K) (GeometricClosure K)).comp a
  have hreg : aΩ (rootDiscriminant K P) ≠ 0 := by
    change algebraMap (LaurentSeries K) (GeometricClosure K)
      (algebraMap (PowerSeries K) (LaurentSeries K) (a (rootDiscriminant K P))) ≠ 0
    apply (map_ne_zero _).mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr ha
  obtain ⟨⟨x₀, hx₀⟩, horbit⟩ := toralRegularPoints K ι X Y P b hb (GeometricClosure K) aΩ hreg
  refine ⟨⟨x₀, fun f => DFunLike.congr_fun hx₀ f⟩, ?_⟩
  intro x hx
  have hmove : ∀ y, IsCameralLift a y → ∃! g : P.weylGroup, x.comp (toralAction K P g) = y :=
    fun y hy => horbit x y (AlgHom.ext hx) (AlgHom.ext hy)
  have h := freeOrbit_of_lifts hx hmove
  let π := cameralMonodromy P x h
  obtain ⟨hopen, hconj, hcyc⟩ := monodromyConductor (LaurentSeries K) (GeometricClosure K)
    K (toralAlgebra K X) P.weylGroup (toralAction K P) x h (toralLie K X) (lieAction K P)
  obtain ⟨hd, -, -, -, -, htame, -, hgen⟩ := tameFactorization K P.weylGroup hunit.ne_zero π hopen
  refine ⟨h, hopen, htame, hmove, ?_, ?_⟩
  · intro y hy h'
    obtain ⟨g, rfl, -⟩ := hmove y hy
    obtain ⟨_, -, heq⟩ := hconj g
    exact heq
  · intro ζ hζ
    have hpos : 0 < Nat.card P.weylGroup := Nat.card_pos
    constructor
    · obtain ⟨σ, -, hσ, -⟩ := tameGenerator K _ hunit.ne_zero ζ hζ
      exact ⟨σ, by simpa only [Nat.div_self hpos, pow_one] using hσ _ (dvd_refl _)⟩
    · intro σ hσ
      have hz := (hgen σ _ (hζ.pow hpos (Nat.div_mul_cancel hd).symm)
        (hσ.of_dvd hunit.ne_zero hd)).1
      exact ⟨hz, (hcyc _ hz).2⟩

end Langlands.Ngo.Local

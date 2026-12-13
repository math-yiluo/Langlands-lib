import Langlands.Geometry.FormalGroup.DieudonneInverseLimit
import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement

/-! # The contravariant functor on actual towers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "PG" => FinitePGroupScheme p k

/-- The actual finite group scheme in degree n, with its torsion bound. -/
abbrev level (G : Tower) (n : ℕ) : PG where
  G := G.inclusions.obj n
  finite := (G.finiteLocallyFree n).1
  flat := (G.finiteLocallyFree n).2.1
  fp := (G.finiteLocallyFree n).2.2
  killed := ⟨n, G.level_nsmul_id_eq_zero n⟩

variable (D : FiniteDieudonneRealization p k)

theorem map_p_pow (T : PG) (n : ℕ) (x : (D.obj T).X) :
    (D.mapHom T T (p ^ n • 𝟙 T.G)).val x = (p : W) ^ n • x := by
  rw [map_nsmul]
  change (p ^ n • (D.mapHom T T (𝟙 T.G)).val) x = _
  rw [D.map_id, LinearMap.smul_apply, LinearMap.id_apply, ← Nat.cast_smul_eq_nsmul W, Nat.cast_pow]

/-- Contravariance turns inclusion into restriction and transfer into injection. -/
abbrev system (G : Tower) : DieudonneSystem p k where
  M n := D.obj (level G n)
  res {m n} h := (D.mapHom (level G m) (level G n) (G.inclusions.map (homOfLE h))).val
  up {m n} h := (D.mapHom (level G n) (level G m) (G.transfer (homOfLE h))).val
  res_inter h := (D.mapHom _ _ _).property
  res_id n x := by
    rw [show homOfLE (le_refl n) = 𝟙 n from rfl, G.inclusions.map_id, D.map_id]
    rfl
  res_comp h j x := by
    rw [← LinearMap.comp_apply, ← D.map_comp, ← G.inclusions.map_comp]
    rfl
  res_surj {m n} h := by
    let i := homOfLE (show n-m ≤ n by omega)
    exact ((D.exact_iff (level G m) (level G n) (level G (n-m)) _ _).mp
      (G.shortExact_of_sum (n-m) m n (by omega) (homOfLE h) i)).2.2
  up_inj {m n} h := by
    let i := homOfLE (show n-m ≤ n by omega)
    exact ((D.exact_iff (level G (n-m)) (level G n) (level G m) _ _).mp
      (G.shortExact_of_sum m (n-m) n (by omega) i (homOfLE h))).1
  exact m n := ((D.exact_iff (level G n) (level G (m+n)) (level G m) _ _).mp
    (G.shortExact m n)).2.1
  mul h x := by
    rw [← LinearMap.comp_apply, ← D.map_comp, G.multiplication]
    exact D.map_p_pow _ _ _
  killed n x := by
    have h := D.map_p_pow (level G n) n x
    rw [show p ^ n • 𝟙 (level G n).G = 0 from G.level_nsmul_id_eq_zero n, map_zero] at h
    exact h.symm

theorem height (G : Tower) (h : ℕ) (hh : G.HasHeight h) :
    Module.finrank W (D.system G).limit.X = h := by
  let x : PrimeSpectrum k := ⟨⊥, inferInstance⟩
  have he := (D.order_eq (level G 1) x).symm.trans (hh 1 x)
  have hl := (D.system G).levelEquiv 1 |>.length_eq
  rw [DieudonneSystem.length_reduction] at hl
  change _ = Module.length W (D.obj (level G 1)).X at hl
  rw [← hl, Nat.cast_one, mul_one, ENat.toNat_natCast, one_mul] at he
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt he

theorem etale (G : Tower) : (∀ n, Etale (G.inclusions.obj n).X.hom) ↔
    Function.Bijective (D.system G).limit.F := by
  rw [(D.system G).bijective_F_iff]
  exact forall_congr' fun n => D.etale_iff (level G n)

variable {G H : PDivisibleGroup (CommRingCat.of k) p}

theorem pull_compat (f : G ⟶ H) (x : (D.system H).sections) {m n : ℕ} (h : m ≤ n) :
    (D.system G).res h ((D.mapHom (level G n) (level H n) (f.app n)).val ((D.system H).ev n x)) =
      (D.mapHom (level G m) (level H m) (f.app m)).val ((D.system H).ev m x) := by
  let i := homOfLE h
  change (D.mapHom (level G m) (level G n) (G.inclusions.map i)).val
    ((D.mapHom (level G n) (level H n) (f.app n)).val _) = _
  rw [← LinearMap.comp_apply, ← D.map_comp, f.naturality, D.map_comp (level G m) (level H m),
    LinearMap.comp_apply]
  exact congrArg (D.mapHom (level G m) (level H m) (f.app m)).val ((D.system H).res_ev h x)

/-- Apply finite pullback level by level. -/
def pull (f : G ⟶ H) : (D.system H).limit.Hom (D.system G).limit := by
  let g (n : ℕ) := D.mapHom (level G n) (level H n) (f.app n)
  let t : (D.system H).sections →ₗ[W] (D.system G).sections := {
    toFun := fun x => ⟨fun n => (g n).val ((D.system H).ev n x), fun h => D.pull_compat f x h⟩
    map_add' := fun x y => (D.system G).ext fun n => (g n).val.map_add ((D.system H).ev n x)
      ((D.system H).ev n y)
    map_smul' := fun a x => (D.system G).ext fun n => (g n).val.map_smul a ((D.system H).ev n x) }
  exact ⟨t, fun x => (D.system G).ext fun n => (g n).property.1 ((D.system H).ev n x),
    fun x => (D.system G).ext fun n => (g n).property.2 ((D.system H).ev n x)⟩

theorem ev_pull (f : G ⟶ H) (n : ℕ) (x : (D.system H).limit.X) :
    (D.system G).ev n ((D.pull f).val x) =
      (D.mapHom (level G n) (level H n) (f.app n)).val ((D.system H).ev n x) := rfl

theorem map_ext {T U : PG} {f g : T.G ⟶ U.G}
    (h : ∀ x, (D.mapHom T U f).val x = (D.mapHom T U g).val x) : f = g :=
  (D.mapHom T U).injective (Subtype.ext (LinearMap.ext h))

theorem pull_injective : Function.Injective (D.pull (G := G) (H := H)) := by
  intro f g h
  apply PDivisibleGroup.Hom.ext
  intro n
  apply D.map_ext (T := level G n) (U := level H n)
  intro x
  obtain ⟨y, rfl⟩ := (D.system H).ev_surjective n x
  exact congrArg (fun t : (D.system H).limit.Hom (D.system G).limit =>
    (D.system G).ev n (t.val y)) h

/-- An intertwiner of limits descends uniquely at each finite level. -/
theorem exists_level (t : (D.system H).limit.Hom (D.system G).limit) (n : ℕ) :
    ∃ f : (level G n).G ⟶ (level H n).G, ∀ x : (D.system H).sections,
      (D.mapHom (level G n) (level H n) f).val ((D.system H).ev n x) =
        (D.system G).ev n (t.val x) := by
  let g := ((D.system G).ev n).comp t.val
  have hz : ∀ x, (D.system H).ev n x = 0 → g x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := ((D.system H).ev_eq_zero_iff n x).mp hx
    rw [map_smul]
    exact (D.system G).killed n _
  let u := DieudonneSystem.descend _ ((D.system H).ev_surjective n) g hz
  have hu (x) : u ((D.system H).ev n x) = (D.system G).ev n (t.val x) :=
    DieudonneSystem.descend_apply _ _ g hz x
  have hi : ((D.system H).M n).Intertwines ((D.system G).M n) u := by
    constructor <;> intro z <;> obtain ⟨x, rfl⟩ := (D.system H).ev_surjective n z
    · rw [← DieudonneSystem.ev_F, hu, hu, t.property.1, DieudonneSystem.ev_F]
    · rw [← DieudonneSystem.ev_V, hu, hu, t.property.2, DieudonneSystem.ev_V]
  obtain ⟨f, hf⟩ := (D.mapHom (level G n) (level H n)).surjective ⟨u, hi⟩
  exact ⟨f, fun x => by rw [hf]; exact hu x⟩

theorem pull_surjective : Function.Surjective (D.pull (G := G) (H := H)) := by
  intro t
  choose f hf using D.exists_level t
  have hn {m n : ℕ} (i : m ⟶ n) : G.inclusions.map i ≫ f n = f m ≫ H.inclusions.map i := by
    apply D.map_ext (T := level G m) (U := level H n)
    intro z
    obtain ⟨x, rfl⟩ := (D.system H).ev_surjective n z
    rw [D.map_comp _ (level G n), D.map_comp _ (level H m), LinearMap.comp_apply,
      LinearMap.comp_apply, hf]
    exact ((D.system G).res_ev (leOfHom i) (t.val x)).trans ((hf m x).symm.trans
      (congrArg (D.mapHom _ _ (f m)).val ((D.system H).res_ev (leOfHom i) x).symm))
  let g : G ⟶ H := PDivisibleGroup.Hom.ofNaturalTransformation
    {app := f, naturality := fun _ _ i => hn i}
  exact ⟨g, Subtype.ext (LinearMap.ext fun x => (D.system G).ext fun n => hf n x)⟩

theorem residue_smul (n : ℕ) (a : ℤ_[p]) (x : ((D.system G).M n).X) :
    (PadicInt.toZModPow n a).val • x = DieudonneModule.padicToWitt p k a • x := by
  let r := (PadicInt.toZModPow n a).val
  have hr : (r : ℤ_[p]) - a ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
    exact ZMod.natCast_zmod_val _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr
  have ht := congrArg (DieudonneModule.padicToWitt p k) hb
  rw [map_sub, map_natCast, map_mul, map_pow, map_natCast] at ht
  rw [← Nat.cast_smul_eq_nsmul W, ← sub_eq_zero, ← sub_smul, ht, mul_smul]
  exact (D.system G).killed n _

theorem pull_smul (a : ℤ_[p]) (f : G ⟶ H) : D.pull (a • f) = a • D.pull f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply (D.system G).ext
  intro n
  change (D.system G).ev n ((D.pull (a • f)).val x) =
    (D.system G).ev n (DieudonneModule.padicToWitt p k a • (D.pull f).val x)
  rw [D.ev_pull, map_smul, D.ev_pull, ← D.residue_smul,
    PDivisibleGroup.smul_eq_comp_padicAction, PDivisibleGroup.Hom.comp_app,
    PDivisibleGroup.padicAction_app, H.levelPadicAction_eq_nsmul_of_le (le_refl n),
    Preadditive.comp_nsmul, Category.comp_id, map_nsmul]
  rfl

/-- The integral, contravariant correspondence on tower morphisms. -/
def homEquiv (G H : Tower) : (G ⟶ H) ≃ₗ[ℤ_[p]] (D.system H).limit.Hom (D.system G).limit :=
  LinearEquiv.ofBijective
    { toFun := D.pull
      map_smul' := D.pull_smul
      map_add' := by
        intro f g
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        apply (D.system G).ext
        intro n
        rw [D.ev_pull, show (f + g).app n = f.app n + g.app n from rfl, map_add]
        rfl }
    ⟨D.pull_injective, D.pull_surjective⟩

theorem homEquiv_id (G : Tower) : (D.homEquiv G G (𝟙 G)).val = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (D.system G).ext
  intro n
  change (D.system G).ev n ((D.pull (𝟙 G)).val x) = _
  rw [D.ev_pull, PDivisibleGroup.Hom.id_app, D.map_id]
  rfl

theorem homEquiv_comp {J : Tower} (f : G ⟶ H) (g : H ⟶ J) :
    (D.homEquiv G J (f ≫ g)).val = (D.homEquiv G H f).val.comp (D.homEquiv H J g).val := by
  apply LinearMap.ext
  intro x
  apply (D.system G).ext
  intro n
  change (D.system G).ev n ((D.pull (f ≫ g)).val x) = _
  rw [D.ev_pull, PDivisibleGroup.Hom.comp_app, D.map_comp _ (level H n)]
  rfl

end Langlands.FiniteDieudonneRealization

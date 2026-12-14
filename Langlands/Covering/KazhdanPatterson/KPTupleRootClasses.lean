import Langlands.Covering.KazhdanPatterson.KPInducedLiftGeometry
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry

/-! # Simultaneous singleton classes in a regular power fibre -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange InducedLift

variable {F : Type} [Field F] {r n k : ℕ} {a : GeneralLinear r F}

/-- A choice of representatives of the torus classes of `a`, with a common
conjugator for each class throughout its power fibre. -/
structure KPTupleRootClasses (n k : ℕ) (a : GeneralLinear r F) where
  g : Fin k → GeneralLinear r F
  d : {t : GeneralLinear r F // t ^ n = a} → Fin k → Fin r → Fˣ
  conj : ∀ t j, (g j)⁻¹ * t.val * g j = diagonalUnits (d t j)
  classes : ∀ t, IsLeviClassSystem (singletons r) t.val (fun j => singletonLevi F (d t j))
  powers : ∀ t, IsLeviClassSystem (singletons r) a (fun j => singletonLevi F (d t j ^ n))

theorem exists_kpTupleRootClasses (n : ℕ) (ha : IsRegularSemisimple a) :
    ∃ k, Nonempty (KPTupleRootClasses n k a) := by
  obtain ⟨k, M, hM⟩ := exists_isLeviClassSystem (singletons r) ha
  choose g hg using hM.1
  choose e he using fun j => fibreEquiv (n := n) (singletons r) ha (g j) (hg j)
  let T := {t : GeneralLinear r F // t ^ n = a}
  let d : T → Fin k → Fin r → Fˣ := fun t j i => determinant (e j t i).val
  have hd (t : T) (j) : singletonLevi F (d t j) = fun i => (e j t i).val :=
    funext fun i => RankinSelberg.scalar_determinant_rankOne (e j t i).val
  have hu (t : T) (j) : (g j)⁻¹ * t.val * g j =
      (singletons r).leviEmbedding F (singletonLevi F (d t j)) := by
    rw [hd]; exact he j t
  have hc (t : T) (j) : (g j)⁻¹ * t.val * g j = diagonalUnits (d t j) := by
    rw [hu, leviEmbedding_singletonLevi_eq_diagonalUnits]
  refine ⟨k, ⟨⟨g, d, hc, fun t => root_classes _ ha hM g hg t.property _ (hu t), ?_⟩⟩⟩
  intro t
  suffices (fun j => singletonLevi F (d t j ^ n)) = M by rw [this]; exact hM
  funext j
  apply (singletons r).leviEmbedding_injective F
  rw [leviEmbedding_singletonLevi_eq_diagonalUnits, map_pow, ← hc, pow_conjugate, t.property, hg]

namespace KPTupleRootClasses

variable (C : KPTupleRootClasses n k a)
  (s t : {x : GeneralLinear r F // x ^ n = a}) (j : Fin k)

theorem pow_eq : C.d t j ^ n = C.d s j ^ n := by
  apply diagonalUnits_injective
  rw [map_pow, map_pow, ← C.conj, ← C.conj, pow_conjugate, pow_conjugate, s.property, t.property]

include C s j in
/-- A torus class gives independent choices of roots of unity on the eigenlines. -/
theorem card [NeZero n] (hζ : (primitiveRoots n F).Nonempty) :
    Nat.card {x : GeneralLinear r F // x ^ n = a} = n ^ r := by
  let T := {x : GeneralLinear r F // x ^ n = a}
  let f : T → Fin r → rootsOfUnity n F := fun u i => ⟨C.d u j i / C.d s j i, by
    rw [mem_rootsOfUnity, div_pow, show C.d u j i ^ n = C.d s j i ^ n from
      congrFun (C.pow_eq s u j) i, div_self']⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      have he : C.d u j = C.d v j := by
        funext i
        exact div_left_inj.mp (congrArg Subtype.val (congrFun huv i))
      apply Subtype.ext
      exact mul_left_cancel (mul_right_cancel ((C.conj u j).trans
        ((congrArg diagonalUnits he).trans (C.conj v j).symm)))
    · intro z
      let b := fun i => (z i).val * C.d s j i
      have hb : b ^ n = C.d s j ^ n := by
        funext i
        simp only [Pi.pow_apply, b, mul_pow, (mem_rootsOfUnity _ _).mp (z i).property, one_mul]
      let u : T := ⟨C.g j * diagonalUnits b * (C.g j)⁻¹, by
        rw [conj_pow, ← map_pow, hb, map_pow, ← C.conj, pow_conjugate, s.property]
        group⟩
      have hu : C.d u j = b := by
        apply diagonalUnits_injective
        rw [← C.conj]
        dsimp only [u]
        group
      refine ⟨u, ?_⟩
      funext i
      apply Subtype.ext
      change C.d u j i / C.d s j i = (z i).val
      rw [hu]; exact mul_div_cancel_right _ _
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, Nat.card_fin,
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity]

end KPTupleRootClasses
end Langlands.KazhdanPatterson

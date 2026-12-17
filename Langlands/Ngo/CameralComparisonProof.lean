import Langlands.Ngo.CameralFixedComparison
import Langlands.Ngo.CameralComparisonRegular
import Langlands.Ngo.CameralYoneda

/-! # The canonical comparison with the fixed Weil restriction, split case

This module proves `CameralComparisonStatement` (Ngô, *Le lemme fondamental*, 2.4.2, for a split
pinned group). The comparison is built from the universal point of the regular centralizer `J`:
the character values of the toral part of the universal point form a point `u` of the fixed Weil
restriction over the coordinate algebra `O` of `J`, which is group-like for the comultiplication
of `O`. By the Yoneda principle `u` defines a homomorphism of group functors `j`, and the values
of `j` satisfy the normalization `Cameral.IsComparison`. Uniqueness and the isomorphism on the
regular locus are `Cameral.IsComparison.unique_regularIso`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo

namespace CameralValues

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

set_option hygiene false in
local notation "ℜ" => toralInvariants k p.rootDatum
set_option hygiene false in
local notation "𝒥" => regularCentralizer b ε
set_option hygiene false in
local notation "𝒪" => ((Lie.coordinateAlgebra (R := CommRingCat.of ℜ) 𝒥 : CommAlgCat _) : Type u)

-- The algebra structure over `k` is inlined (`letI`), as are the instances in the statements
-- of the lemmas used.
set_option linter.style.haveILetI false in
/-- **Existence of a normalized comparison.** The point of the fixed Weil restriction given by
the character values of the toral part of the universal point of `J` defines a comparison
satisfying `Cameral.IsComparison`. -/
theorem exists_isComparison (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) :
    ∃ j : affinePointFunctor 𝒥 ⟶ Cameral.fixed k p.rootDatum, Cameral.IsComparison p b ε j := by
  letI : Algebra k 𝒪 := ((algebraMap ℜ 𝒪).comp (algebraMap k ℜ)).toAlgebra
  haveI : IsScalarTower k ℜ 𝒪 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := flat_coordinateAlgebra_regularCentralizer p hc b hb χ hχ ε hε
  have ha : b.act (Cameral.jPoint b ε 𝒪 (Cameral.univ (R := ℜ) 𝒥)) (baseValue p ε 𝒪) = baseValue p ε 𝒪 :=
    (Cameral.exists_jPoint_iff b ε (A := 𝒪) _).mp ⟨Cameral.univ (R := ℜ) 𝒥, rfl⟩
  have hmul : Lie.affineMap G ((Cameral.pointComul (R := ℜ) 𝒥).restrictScalars k)
        (Cameral.jPoint b ε 𝒪 (Cameral.univ (R := ℜ) 𝒥)) =
      Lie.affineMap G ((pairLeft p 𝒪).restrictScalars k) (Cameral.jPoint b ε 𝒪 (Cameral.univ (R := ℜ) 𝒥)) *
        Lie.affineMap G ((pairRight p 𝒪).restrictScalars k)
          (Cameral.jPoint b ε 𝒪 (Cameral.univ (R := ℜ) 𝒥)) :=
    (Cameral.jPoint_map b ε (Cameral.pointComul (R := ℜ) 𝒥) (Cameral.univ (R := ℜ) 𝒥)).symm.trans <|
      (congrArg (Cameral.jPoint b ε (𝒪 ⊗[ℜ] 𝒪)) (Cameral.map_pointComul (R := ℜ) 𝒥)).trans <|
        ((Cameral.jPoint b ε (𝒪 ⊗[ℜ] 𝒪)).map_mul _ _).trans <|
          congrArg₂ (· * ·) (Cameral.jPoint_map b ε (pairLeft p 𝒪) (Cameral.univ (R := ℜ) 𝒥))
            (Cameral.jPoint_map b ε (pairRight p 𝒪) (Cameral.univ (R := ℜ) 𝒥))
  obtain ⟨u, hu, hum⟩ := exists_fixed hc hb hχ hε ha (Cameral.pointComul (R := ℜ) 𝒥) hmul
  obtain ⟨j, hj⟩ := Cameral.exists_of_univ (R := ℜ) 𝒥 (Cameral.fixed k p.rootDatum) u hum
  exact ⟨j, isComparison_of_values hc hb hχ hε (Cameral.univ (R := ℜ) 𝒥) u hu fun A _ _ a' =>
    ⟨Lie.pointCoordinates (R := CommRingCat.of ℜ) 𝒥 a', (Cameral.map_univ (R := ℜ) 𝒥 a').symm, hj _ a'⟩⟩

end CameralValues

/-- **Ngô 2.4.2, split case.** -/
theorem cameralComparison : CameralComparisonStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε
  obtain ⟨j, hj⟩ := CameralValues.exists_isComparison hc hb hχ hε
  have h := Cameral.IsComparison.unique_regularIso hc hb hχ hε hj
  exact ⟨j, hj, h.1, h.2⟩

end Langlands.Ngo

import Langlands.Covering.KazhdanPatterson.CoordinateComposition
import Langlands.Covering.KazhdanPatterson.DeterminantBruhatFactors

/-! # General linear block factors in the ambient determinant embedding -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {m n : ℕ} {F : Type*} [Field F] (f : Fin m ↪ Fin n)

/-- Insert a general linear block and then apply the determinant embedding. -/
noncomputable def determinantCoordinateMap : GeneralLinear m F →* SpecialLinearGroup (Fin (n + 1)) F :=
  determinantEmbedding.comp (glCoordinateEmbedding f)

@[simp]
theorem determinantCoordinateMap_apply (g : GeneralLinear m F) :
    determinantCoordinateMap f g = determinantEmbedding (glCoordinateEmbedding f g) := rfl

/-- A block of determinant one has exactly its ordinary special-linear coordinate insertion. -/
theorem determinantCoordinateMap_toGL (g : SpecialLinearGroup (Fin m) F) :
    determinantCoordinateMap f (toGL g) = slCoordinateEmbedding (f.trans Fin.castSuccEmb) g := by
  rw [determinantCoordinateMap_apply, determinantEmbedding_glCoordinateEmbedding, determinantEmbedding_toGL]
  change ((slCoordinateEmbedding (determinantCoordinateEmbedding f)).comp (slCoordinateEmbedding Fin.castSuccEmb)) g = _
  rw [slCoordinateEmbedding_comp]
  congr 2
  apply Function.Embedding.ext
  exact determinantCoordinateEmbedding_castSucc f

/-- The unipotent factors insert by a homomorphism into the ambient upper-unipotent subgroup. -/
noncomputable def determinantCoordinateUnipotent (hf : StrictMono f) :
    GeneralLinear.upperUnipotent m F →* slUpperUnipotent (n + 1) F :=
  ((determinantCoordinateMap f).comp (GeneralLinear.upperUnipotent m F).subtype).codRestrict _ (fun u => by
    change determinantEmbedding (glCoordinateEmbedding f u.val) ∈ slUpperUnipotent (n + 1) F
    rw [determinantEmbedding_glCoordinateEmbedding]
    exact slCoordinateEmbedding_mem_upperUnipotent _ (determinantCoordinateEmbedding_strictMono f hf)
      ⟨determinantEmbedding u.val, determinantEmbedding_mem_upperUnipotent u⟩)

@[simp]
theorem determinantCoordinateUnipotent_val (hf : StrictMono f) (u : GeneralLinear.upperUnipotent m F) :
    (determinantCoordinateUnipotent f hf u).val = determinantCoordinateMap f u.val := rfl

/-- The block diagonal factor followed by determinant insertion lies in the ambient diagonal torus. -/
noncomputable def determinantCoordinateDiagonal (d : Fin m → Fˣ) : slDiagonalTorus n F :=
  ⟨determinantCoordinateMap f (diagonalUnits d), by
    rw [determinantCoordinateMap_apply, glCoordinateEmbedding_diagonalUnits]
    exact determinantEmbedding_mem_diagonal _⟩

@[simp]
theorem determinantCoordinateDiagonal_val (d : Fin m → Fˣ) :
    (determinantCoordinateDiagonal f d).val = determinantCoordinateMap f (diagonalUnits d) := rfl

/-- Separated coordinate intervals are disjoint. -/
theorem intervalCoordinateEmbedding_disjoint {l m n : ℕ} (a b : ℕ) (ha : a + l ≤ n) (hb : b + m ≤ n)
    (hab : a + l ≤ b) :
    Disjoint (Set.range (intervalCoordinateEmbedding a ha)) (Set.range (intervalCoordinateEmbedding b hb)) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  have h₁ := (mem_range_intervalCoordinateEmbedding a ha i).mp hi
  have h₂ := (mem_range_intervalCoordinateEmbedding b hb i).mp hj
  omega

/-- Determinant-embedded matrices in disjoint original blocks commute. -/
theorem determinantCoordinateMap_commute {l : ℕ} (f' : Fin l ↪ Fin n)
    (h : Disjoint (Set.range f) (Set.range f')) (g : GeneralLinear m F) (g' : GeneralLinear l F) :
    Commute (determinantCoordinateMap f g) (determinantCoordinateMap f' g') :=
  (glCoordinateEmbedding_commute f f' h g g').map determinantEmbedding

/-- Root matrices on a block remain root matrices at the included coordinates. -/
theorem determinantCoordinateMap_transvection {i j : Fin m} (hij : i ≠ j) (x : F) :
    determinantCoordinateMap f (toGL (transvection hij x)) =
      transvection (i := (f i).castSucc) (j := (f j).castSucc)
        ((f.trans Fin.castSuccEmb).injective.ne hij) x := by
  rw [determinantCoordinateMap_toGL, slCoordinateEmbedding_transvection]
  rfl

/-- A signed Weyl matrix embeds as the signed Weyl matrix of the extended permutation. -/
theorem determinantCoordinateMap_weyl {r : ℕ} (a : ℕ) (ha : a + (r + 1) ≤ n)
    (w : Equiv.Perm (Fin (r + 1))) :
    determinantCoordinateMap (intervalCoordinateEmbedding a ha) (toGL (weylMatrix (F := F) w)) =
      weylMatrix (coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ n + 1)) w) := by
  rw [determinantCoordinateMap_toGL]
  have hi : (intervalCoordinateEmbedding a ha).trans Fin.castSuccEmb =
      intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ n + 1) := by
    apply Function.Embedding.ext
    intro i
    rfl
  rw [hi, slCoordinateEmbedding_interval_weylMatrix]

end Langlands.KazhdanPatterson

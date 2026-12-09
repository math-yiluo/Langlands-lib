import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SphericalFunction
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# A compact basis adapted to the Iwasawa splitting

The compact Lie algebra splits into the compact centralizer of the split subspace and
the image of the positive nilpotent space under `Y ↦ Y - dagger Y`.
-/

noncomputable section

open Function Submodule

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "T₀" => LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)

private theorem dagger_dagger (Y : R.lieAlgebra) : R.daggerLie (R.daggerLie Y) = Y :=
  Subtype.ext (R.dagger.apply_apply (Y : 𝔸))

private theorem dagger_mem_eigenspace {Y : R.lieAlgebra} {t : ℝ} (hY : Y ∈ (T₀).eigenspace t) :
    R.daggerLie Y ∈ (T₀).eigenspace (-t) := by
  have hH := R.mem_pSpace.mp (d.isMaximalAbelian.prop.1 d.direction.property)
  have h := congrArg (fun Z : R.lieAlgebra => R.dagger (Z : 𝔸))
    (Module.End.mem_eigenspace_iff.mp hY)
  let H : 𝔸 := (d.direction : R.lieAlgebra)
  change R.dagger (H * Y - Y * H) = R.dagger (t • (Y : 𝔸)) at h
  simp only [R.dagger.linear.map_sub, R.dagger.apply_mul, R.dagger.apply_smul, hH, H] at h
  apply Module.End.mem_eigenspace_iff.mpr
  apply Subtype.ext
  change H * R.dagger Y - R.dagger Y * H = (-t) • R.dagger Y
  rw [neg_smul, ← h, neg_sub]

private theorem nilpotent_disjoint_zero_sup_dagger :
    Disjoint N₀ ((T₀).eigenspace 0 ⊔ Submodule.map R.daggerLie N₀) := by
  let pos : Set ℝ := {t | 0 < t}
  let nonpos : Set ℝ := {t | t ≤ 0}
  have hsets : Disjoint pos nonpos :=
    Set.disjoint_left.mpr fun t hp hn =>
      (not_lt_of_ge (show t ≤ 0 from hn)) (show 0 < t from hp)
  have hd := (T₀).eigenspaces_iSupIndep.disjoint_biSup_biSup hsets
  rw [← iSup_subtype'', ← iSup_subtype''] at hd
  refine hd.mono_right (sup_le (le_iSup (fun t : nonpos => (T₀).eigenspace t.val)
    ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩) ?_)
  rw [iwasawaNilpotentSpace, Submodule.map_iSup]
  refine iSup_le fun t => le_trans ?_
    (le_iSup (fun s : nonpos => (T₀).eigenspace s.val) ⟨-t.val, neg_nonpos.mpr t.property.le⟩)
  rintro _ ⟨Y, hY, rfl⟩
  exact d.dagger_mem_eigenspace hY

private theorem sub_dagger_mem_compact (Y : R.lieAlgebra) : Y - R.daggerLie Y ∈ R.realKAlgebra := by
  rw [R.mem_realKAlgebra]
  change R.dagger ((Y : 𝔸) - R.dagger Y) = -((Y : 𝔸) - R.dagger Y)
  rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]

/-- A basis of the nilpotent Lie algebra extends to compact directions by skew-symmetrizing
the nilpotent vectors and adjoining a basis of the compact centralizer. -/
def CompactRootBasisStatement {n : ℕ} (b : Module.Basis (Fin n) ℝ N₀) : Prop :=
  ∃ (m : ℕ) (c : Module.Basis (Fin m ⊕ Fin n) ℝ R.compactLieAlgebra),
    (∀ i (H : d.split), Commute ((H : R.lieAlgebra) : 𝔸) (c (Sum.inl i) : 𝔸)) ∧
    (∀ i, (c (Sum.inr i) : 𝔸) =
      ((b i : R.lieAlgebra) : 𝔸) - R.dagger ((b i : R.lieAlgebra) : 𝔸))

theorem compactRootBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ N₀) :
    d.CompactRootBasisStatement b := by
  let Z := (T₀).eigenspace 0
  let M := Z ⊓ R.realKAlgebra.toSubmodule
  let f : M × N₀ →ₗ[ℝ] R.lieAlgebra :=
    M.subtype.coprod ((LinearMap.id - R.daggerLie).comp (Submodule.subtype N₀))
  have hf (x : M × N₀) : f x = (x.1 : R.lieAlgebra) + ((x.2 : R.lieAlgebra) - R.daggerLie x.2) :=
    rfl
  have hK (x : M × N₀) : (f x : 𝔸) ∈ R.compactLieAlgebra := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact ⟨f x, by
      rw [hf]
      exact R.realKAlgebra.add_mem x.1.property.2 (sub_dagger_mem_compact (R := R) x.2), rfl⟩
  let fK := (R.lieAlgebra.toSubmodule.subtype.comp f).codRestrict R.compactLieAlgebra hK
  have hinj : Injective fK := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, y⟩ he
    have h : f (z, y) = 0 := by
      apply Subtype.ext
      exact congrArg (fun x : R.compactLieAlgebra => (x : 𝔸)) he
    have hy : (y : R.lieAlgebra) = R.daggerLie y - z := by
      calc
        _ = f (z, y) + (R.daggerLie y - z) := by rw [hf]; abel
        _ = _ := by rw [h, zero_add]
    have hy' : (y : R.lieAlgebra) ∈ Z ⊔ Submodule.map R.daggerLie N₀ := by
      rw [hy]
      exact Submodule.sub_mem _
        ((le_sup_right : Submodule.map R.daggerLie N₀ ≤ Z ⊔ Submodule.map R.daggerLie N₀)
          (show R.daggerLie y ∈ Submodule.map R.daggerLie N₀ from
            ⟨y, y.property, rfl⟩))
        ((le_sup_left : Z ≤ Z ⊔ Submodule.map R.daggerLie N₀) z.property.1)
    have hy0 : y = 0 := Subtype.ext
      (Submodule.disjoint_def.mp d.nilpotent_disjoint_zero_sup_dagger y y.property hy')
    subst y
    have hz : z = 0 := Subtype.ext (by simpa [hf] using h)
    simp [hz]
  have hsurj : Surjective fK := by
    rintro ⟨x, hx⟩
    rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hx
    obtain ⟨X, hX, rfl⟩ := hx
    have hdecomp : X ∈ N₀ ⊔ Z ⊔ Submodule.map R.daggerLie N₀ := by
      rw [R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top
        (d.isMaximalAbelian.prop.1 d.direction.property)]
      trivial
    obtain ⟨u, hu, _, ⟨w, hw, rfl⟩, hXeq⟩ := Submodule.mem_sup.mp hdecomp
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
    have hskew : R.daggerLie X = -X := Subtype.ext (R.mem_realKAlgebra.mp hX)
    have hZ : z - R.daggerLie z ∈ Z := by
      apply Z.sub_mem hz
      simpa only [neg_zero] using d.dagger_mem_eigenspace hz
    let c : M := ⟨(1 / 2 : ℝ) • (z - R.daggerLie z),
      ⟨Z.smul_mem _ hZ, R.realKAlgebra.smul_mem _ (sub_dagger_mem_compact (R := R) z)⟩⟩
    let v : N₀ := ⟨(1 / 2 : ℝ) • (y - w), Submodule.smul_mem _ _ (Submodule.sub_mem _ hy hw)⟩
    refine ⟨(c, v), Subtype.ext (congrArg (fun x : R.lieAlgebra => (x : 𝔸)) ?_)⟩
    calc
      _ = (1 / 2 : ℝ) • (X - R.daggerLie X) := by
        rw [hf, ← hXeq]
        change (1 / 2 : ℝ) • (z - R.daggerLie z) + ((1 / 2 : ℝ) • (y - w) -
          R.daggerLie ((1 / 2 : ℝ) • (y - w))) =
            (1 / 2 : ℝ) • ((y + z + R.daggerLie w) - R.daggerLie (y + z + R.daggerLie w))
        rw [map_smul, ← smul_sub, ← smul_add]
        simp only [map_add, map_sub, dagger_dagger]
        congr 1
        abel
      _ = X := by
        rw [hskew, sub_neg_eq_add, ← two_smul ℝ X, smul_smul]
        norm_num
  let e := LinearEquiv.ofBijective fK ⟨hinj, hsurj⟩
  let a := Module.finBasis ℝ M
  let c := (a.prod b).map e
  refine ⟨_, c, ?_, ?_⟩
  · intro i H
    have h : ⁅(d.direction : R.lieAlgebra), (a i : R.lieAlgebra)⁆ = 0 := by
      simpa only [LieAlgebra.ad_apply, zero_smul] using (Module.End.mem_eigenspace_iff.mp
        (a i).property.1 : T₀ (a i) = (0 : ℝ) • (a i : R.lieAlgebra))
    have hv : (c (Sum.inl i) : 𝔸) = ((a i : R.lieAlgebra) : 𝔸) := by
      simp only [c, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply]
      change (f (a i, 0) : 𝔸) = ((a i : R.lieAlgebra) : 𝔸)
      simp [hf]
    rw [hv]
    exact sub_eq_zero.mp (congrArg Subtype.val ((d.isRegular _).mp h H))
  · intro i
    simp only [c, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply]
    change (f (0, b i) : 𝔸) = ((b i : R.lieAlgebra) : 𝔸) - R.dagger ((b i : R.lieAlgebra) : 𝔸)
    simp [hf, daggerLie]

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

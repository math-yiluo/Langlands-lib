import Langlands.Geometry.Building.KPMoyPrasadIsomorphismProof
import Langlands.Geometry.Building.KPLieFiltrationOnBuilding
import Langlands.Geometry.Building.TorusInvariantConvex

/-! # Convexity of the locus of a Lie lattice condition -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

open MoyPrasadIsomorphism

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} (L : P.LieFiltrationData)

private theorem rootLie_le_of_direction (a : relativeRoots P.i) {x y : P.Apartment}
    (h : 0 ≤ rootForm P.i a (y -ᵥ x)) (r : NNReal) : L.rootLie x a r ≤ L.rootLie y a r := by
  refine iSup₂_le fun ψ hψ => iSup_le fun hx => L.affineRootLie_le_rootLie ψ hψ (hx.trans ?_)
  rw [← hψ, AffineMap.linear_apply_vsub] at h
  exact sub_nonneg.mp h

private theorem rootBlock_le_of_direction (a : relativeRoots P.i) {x y : P.Apartment}
    (h : 0 ≤ rootForm P.i a (y -ᵥ x)) (r : NNReal) :
    L.rootBlockLie x a r ≤ L.lieFiltration y r := by
  have hle (b : relativeRoots P.i) (hb : 0 ≤ rootForm P.i b (y -ᵥ x)) :=
    (L.rootLie_le_of_direction b hb r).trans (L.rootLie_le_lieFiltration y b r)
  refine sup_le (hle a h) (iSup₂_le fun b hb => hle b ?_)
  have h2 : 2 • a.val ∈ relativeRoots P.i := hb ▸ b.property
  rw [show b = ⟨2 • a.val, h2⟩ from Subtype.ext hb, rootForm_nsmul a.property 2 h2,
    LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) h

private theorem mem_of_rootBlock_endpoints (a : relativeRoots P.i) {x y : P.Apartment}
    {r : NNReal} {X : GenericLie 𝒪[F] G} (hx : X ∈ L.rootBlockLie x a r)
    (hy : X ∈ L.rootBlockLie y a r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    X ∈ L.lieFiltration (AffineMap.lineMap x y t) r := by
  rcases le_total 0 (rootForm P.i a (y -ᵥ x)) with h | h
  · refine L.rootBlock_le_of_direction a ?_ _ hx
    rw [AffineMap.lineMap_apply, vadd_vsub, map_smul, smul_eq_mul]
    exact mul_nonneg ht.1 h
  · refine L.rootBlock_le_of_direction a ?_ _ hy
    rw [← AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply, vadd_vsub, map_smul,
      smul_eq_mul, ← neg_vsub_eq_vsub_rev, map_neg]
    exact mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr h)

/-- At nonnegative depth the lattice at any point of a segment contains
both endpoint lattices' intersection, also for nonreduced root systems. -/
theorem mem_lieFiltration_lineMap (hP : P.SatisfiesApartmentAxioms)
    {x y : P.Apartment} {r : NNReal} {X : GenericLie 𝒪[F] G} (hx : X ∈ L.lieFiltration x r)
    (hy : X ∈ L.lieFiltration y r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    X ∈ L.lieFiltration (AffineMap.lineMap x y t) r := by
  classical
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  have hfin (v : cocharacterLattice P.S) :
      (RelativeRoot.indivisiblePositiveRoots P.i v).Finite :=
    (P.isMaximalSplitTorus.1.1.finite_relativeRoots P.i).subset (fun _ ha => ha.1.1)
  obtain ⟨nneg, eneg, hrneg⟩ := (hfin (-ν)).fin_embedding
  obtain ⟨npos, epos, hrpos⟩ := (hfin ν).fin_embedding
  have hn (j : Fin nneg) : eneg j ∈ relativeRoots P.i :=
    (show eneg j ∈ RelativeRoot.indivisiblePositiveRoots P.i (-ν) from
      hrneg ▸ Set.mem_range_self j).1.1
  have hp (j : Fin npos) : epos j ∈ relativeRoots P.i :=
    (show epos j ∈ RelativeRoot.indivisiblePositiveRoots P.i ν from
      hrpos ▸ Set.mem_range_self j).1.1
  have decomp := fun z (hz : X ∈ L.lieFiltration z r) =>
    exists_sum_eq_of_mem_lieFiltration L z hn hp
      (fun _ hb => exists_eq_or_double_of_mem_relativeRoots hP hν hrneg hrpos hb) r hz
  obtain ⟨n, c, p, hn₁, hc, hp₁, he⟩ := decomp x hx
  obtain ⟨n', c', p', hn₂, -, hp₂, he'⟩ := decomp y hy
  let E := GenericLie.equiv 𝒪[F] G
  obtain ⟨h₁, -, h₂⟩ := eq_zero_of_sum_pairWeightSpace_eq_zero hP hν eneg.injective hrneg
    epos.injective hrpos (wn := fun j => E (n j - n' j))
    (z := E (GenericLie.map 𝒪[F] P.centralizer.j (c - c'))) (wp := fun j => E (p j - p' j))
    (fun j => by
      rw [map_sub]
      exact sub_mem (rootBlockLie_mem_pairWeightSpace hP hν L x (hn j) r (hn₁ j))
        (rootBlockLie_mem_pairWeightSpace hP hν L y (hn j) r (hn₂ j)))
    (equiv_map_centralizer_mem_weightSpace_zero _)
    (fun j => by
      rw [map_sub]
      exact sub_mem (rootBlockLie_mem_pairWeightSpace hP hν L x (hp j) r (hp₁ j))
        (rootBlockLie_mem_pairWeightSpace hP hν L y (hp j) r (hp₂ j)))
    (by
      have key := sub_eq_zero.mpr (congrArg E (he.trans he'.symm))
      rw [← key]
      simp only [map_sub, map_add, map_sum, Finset.sum_sub_distrib]
      abel)
  have hneg : n = n' := funext fun j => sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff E).mp (h₁ j))
  have hpos : p = p' := funext fun j => sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff E).mp (h₂ j))
  subst n' p'
  rw [← he]
  exact add_mem (add_mem (sum_mem fun j _ => L.mem_of_rootBlock_endpoints _ (hn₁ j) (hn₂ j) ht)
    (L.centralizerLieImage_le_lieFiltration _ r (Submodule.mem_map_of_mem hc)))
    (sum_mem fun j _ => L.mem_of_rootBlock_endpoints _ (hp₁ j) (hp₂ j) ht)

/-- For a fixed vector and real depth, membership in the Lie lattice is
convex in every translated chart of the reduced building. -/
theorem isChartConvex_mem_lieFiltrationOnBuilding (hP : P.SatisfiesApartmentAxioms)
    (hL : L.IsAdjointCompatible) (X : GenericLie 𝒪[F] G) (r : ℝ) :
    P.IsChartConvex {z | X ∈ L.lieFiltrationOnBuilding hL z r} := by
  intro g x y hx hy t ht
  simp only [Set.mem_ofPred_eq, lieFiltrationOnBuilding_smul_apartmentMap] at hx hy ⊢
  obtain ⟨Y, hxY, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨Z, hyZ, he⟩ := Submodule.mem_map.mp hy
  have he' := congrArg (GenericLie.adjoint 𝒪[F] g⁻¹) he
  rw [← GenericLie.adjoint_mul, ← GenericLie.adjoint_mul, inv_mul_cancel,
    GenericLie.adjoint_one, GenericLie.adjoint_one] at he'
  subst Z
  refine Submodule.mem_map.mpr ⟨Y, ?_, rfl⟩
  rw [mem_lieFiltrationReal] at hxY hyZ ⊢
  exact fun a ha => L.mem_lieFiltration_lineMap hP (hxY a ha) (hyZ a ha) ht

end Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

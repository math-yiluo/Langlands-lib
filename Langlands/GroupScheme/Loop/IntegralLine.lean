import Langlands.GroupScheme.Chevalley.ActualLineStabilizer
import Langlands.GroupScheme.IntegralLinearEmbedding.ClosedEmbedding

/-! # Integral line stabilizers over a principal ideal domain -/

noncomputable section

universe u

open Module TensorProduct Coalgebra
open scoped Matrix Classical

namespace Langlands.GroupScheme.IntegralLinearEmbedding

open Chevalley

section Basis

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [IsTorsionFree R M]
  {C : Type*} [AddCommGroup C] [Module R C] [IsTorsionFree R C]

/-- Adapt a basis to the kernel of a map to a torsion-free module. The image is
finite free, so the kernel is a direct summand. -/
theorem exists_kernel_basis (q : M →ₗ[R] C) :
    ∃ (N d : ℕ) (b : Basis (Fin N) R M) (s : Fin d ↪o Fin N),
      LinearMap.ker q = coordinateSpan b s.toEmbedding := by
  let W := LinearMap.ker q
  have : IsTorsionFree R (LinearMap.range q) :=
    Function.Injective.moduleIsTorsionFree (LinearMap.range q).subtype Subtype.val_injective
      (fun _ _ => rfl)
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  let p : M →ₗ[R] W :=
    (LinearMap.id - g ∘ₗ q.rangeRestrict).codRestrict W fun x => by
      have hx := LinearMap.congr_fun hg (q.rangeRestrict x)
      change q (x - g (q.rangeRestrict x)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hx).symm
  let U := LinearMap.ker p
  have hU : IsCompl W U := LinearMap.isCompl_of_proj (f := p) fun x => by
    have hx : q.rangeRestrict x = 0 := Subtype.ext x.2
    apply Subtype.ext
    change (x : M) - g (q.rangeRestrict x) = x
    rw [hx, map_zero, sub_zero]
  have : IsTorsionFree R W :=
    Function.Injective.moduleIsTorsionFree W.subtype Subtype.val_injective (fun _ _ => rfl)
  have : IsTorsionFree R U :=
    Function.Injective.moduleIsTorsionFree U.subtype Subtype.val_injective (fun _ _ => rfl)
  obtain ⟨d, w⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := W)
  obtain ⟨c, v⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := U)
  let b : Basis (Fin (d + c)) R M :=
    ((w.prod v).map (W.prodEquivOfIsCompl U hU)).reindex finSumFinEquiv
  let s : Fin d ↪o Fin (d + c) := Fin.castAddOrderEmb c
  have hb (i : Fin d) : b (s i) = (w i : M) := by
    simp only [b, Basis.reindex_apply, Basis.map_apply]
    change W.prodEquivOfIsCompl U hU
      ((w.prod v) (finSumFinEquiv.symm (Fin.castAdd c i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    simp [Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨d + c, d, b, s, le_antisymm ?_ ?_⟩
  · intro x hx
    have hsum := congrArg Subtype.val (w.sum_repr (⟨x, hx⟩ : W))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (hb i ▸ Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change b (s i) ∈ W
    rw [hb]
    exact (w i).2

end Basis

private theorem tensor_ker {R M C : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup C] [Module R C] [Module.Flat R C]
    (r : M →ₗ[R] C) (t : M ⊗[R] C) (ht : r.rTensor C t = 0) :
    ∃ u, (LinearMap.ker r).subtype.rTensor C u = t := by
  have he := Module.Flat.rTensor_exact C (LinearMap.exact_subtype_ker_map r)
  exact (he t).mp ht

section Coefficients

variable {R : Type*} [CommRing R]
  {B : Type*} [CommRing B] [Bialgebra R B]
  {C : Type*} [CommRing C] [Bialgebra R C]
  (q : B →ₐc[R] C) {V : Submodule R B} {N d : ℕ} (b : Basis (Fin N) R V)
  (s : Fin d ↪ Fin N)
  (hV : ∀ v ∈ V, comul (R := R) v ∈ LinearMap.range (V.subtype.rTensor B))
  (hker : LinearMap.ker (q.toLinearMap ∘ₗ V.subtype) = coordinateSpan b s)

include hker in
private theorem basis_restrict_zero (i : Fin d) : q (b (s i) : B) = 0 := by
  change b (s i) ∈ LinearMap.ker (q.toLinearMap ∘ₗ V.subtype)
  rw [hker]
  exact Submodule.subset_span ⟨i, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
include hker in
/-- Work over the subgroup coordinate algebra itself. Its flatness makes
restriction exact after tensoring, forcing the lower left block to vanish. -/
theorem coefficient_restrict_zero [Module.Flat R C] (i : Fin d) (j : Fin N)
    (hj : j ∉ Set.range s) : q (coefficientMatrix b hV j (s i)) = 0 := by
  let r := q.toLinearMap ∘ₗ V.subtype
  let t : V ⊗[R] C := ∑ k, b k ⊗ₜ[R] q (coefficientMatrix b hV k (s i))
  have ht : r.rTensor C t = 0 := by
    have hc : TensorProduct.map q.toLinearMap q.toLinearMap (comul (b (s i) : B)) =
        comul (R := R) (q (b (s i) : B)) := LinearMap.congr_fun q.map_comp_comul _
    rw [basis_restrict_zero q b s hker i, map_zero, comul_basis b hV, map_sum] at hc
    simp only [t, map_sum, LinearMap.rTensor_tmul]
    simp only [TensorProduct.map_tmul] at hc
    exact hc
  obtain ⟨u, hu⟩ := tensor_ker r t ht
  have hz : b.coord j ∘ₗ (LinearMap.ker r).subtype = 0 := by
    apply LinearMap.ext
    intro x
    exact (mem_coordinateSpan_iff b s _).mp (hker ▸ x.2) j hj
  have hz' : (b.coord j).rTensor C t = 0 := by
    rw [← hu, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hz, LinearMap.rTensor_zero]
    rfl
  have h := congrArg (TensorProduct.lid R C) hz'
  simpa [t, map_sum, Basis.coord_apply, Finsupp.single_apply] using h

include hker in
private theorem basis_value_zero {A : Type*} [CommRing A] [Algebra R A]
    (f : B →ₐ[R] A) (i : Fin d)
    (hf : ∀ j : Fin N, j ∉ Set.range s → f (coefficientMatrix b hV j (s i)) = 0) :
    f (b (s i) : B) = 0 := by
  have h := rTensor_counit_comul (R := R) (b (s i) : B)
  rw [comul_basis b hV, map_sum] at h
  have h' := congrArg (TensorProduct.lid R B) h
  simp only [LinearMap.rTensor_tmul, map_sum, TensorProduct.lid_tmul, one_smul] at h'
  rw [← h', map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases hj : j ∈ Set.range s
  · obtain ⟨l, rfl⟩ := hj
    rw [← CoalgHomClass.counit_comp_apply q, basis_restrict_zero q b s hker l,
      map_zero, zero_smul]
  · rw [hf j hj, smul_zero]

include hker in
/-- On arbitrary algebra points the vanishing of the lower left block is equivalent
to factoring through the coordinate restriction. -/
theorem factors_iff_block_zero [Module.Flat R C] (hq : Function.Surjective q)
    (S : Finset B) (hS : Ideal.span (S : Set B) = RingHom.ker q.toAlgHom.toRingHom)
    (hSV : (S : Set B) ⊆ V) {A : Type*} [CommRing A] [Algebra R A] (f : B →ₐ[R] A) :
    (∃ ψ : C →ₐ[R] A, ψ.comp q.toAlgHom = f) ↔
      ∀ (i : Fin d) (j : Fin N), j ∉ Set.range s →
        f (coefficientMatrix b hV j (s i)) = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ i j hj
    change ψ (q _) = 0
    rw [coefficient_restrict_zero q b s hV hker i j hj, map_zero]
  · intro hf
    have hle : LinearMap.ker (q.toLinearMap ∘ₗ V.subtype) ≤
        LinearMap.ker (f.toLinearMap ∘ₗ V.subtype) := by
      rw [hker]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact basis_value_zero q b s hV hker f i (hf i)
    have h : RingHom.ker q.toAlgHom.toRingHom ≤ RingHom.ker f.toRingHom := by
      rw [← hS, Ideal.span_le]
      intro x hx
      have hx' : x ∈ RingHom.ker q.toAlgHom.toRingHom :=
        hS ▸ (Ideal.subset_span hx : x ∈ Ideal.span (S : Set B))
      exact hle (show (⟨x, hSV hx⟩ : V) ∈ LinearMap.ker (q.toLinearMap ∘ₗ V.subtype) from hx')
    exact ⟨AlgHom.liftOfSurjective q.toAlgHom hq f h,
      AlgHom.liftOfSurjective_comp q.toAlgHom hq f h⟩

end Coefficients

open CategoryTheory Opposite AlgebraicGeometry AffineLinearEmbedding
open scoped CategoryTheory.MonObj

section Representations

variable {R : CommRingCat.{u}} [IsDomain R] [IsPrincipalIdealRing R]
  {F H : CommAlgCat.{u} R ⥤ GrpCat.{u}}
  {B C : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat).CorepresentableBy B)
  (d : (H ⋙ forget GrpCat).CorepresentableBy C)
  (α : H ⟶ F)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Chevalley's line for a closed flat subgroup in a flat finite-type affine group,
in corepresentable coordinates over a principal ideal domain. -/
theorem exists_corepresented_line_of_pid [Module.Flat R B] [Module.Flat R C]
    [Algebra.FiniteType R B] (hc : IsClosedSubgroup (Corepresented.groupSchemeMap d e α)) :
    ∃ (N r : ℕ) (s : Fin r ↪o Fin N)
      (ρ : MatrixRepresentation (Corepresented.groupScheme F e) (Set.powersetCard (Fin N) r)),
      ∀ (T : Over (Spec R)) (x : T ⟶ (Corepresented.groupScheme F e).X),
        x ∈ (SubgroupFunctor.range (Corepresented.groupSchemeMap d e α)).carrier T ↔
          ∃ u : Γ(T.left, ⊤)ˣ,
            (ρ.pointMatrix T x :
              Matrix (Set.powersetCard (Fin N) r) (Set.powersetCard (Fin N) r) Γ(T.left, ⊤)) *ᵥ
                Pi.single (Set.powersetCard.ofFinEmbEquiv s) 1 =
              (u : Γ(T.left, ⊤)) •
                (Pi.single (Set.powersetCard.ofFinEmbEquiv s) (1 : Γ(T.left, ⊤)) :
                  Set.powersetCard (Fin N) r → Γ(T.left, ⊤)) := by
  let := bialgebra e
  let := bialgebra d
  let q := coordinateRestrictionBialgHom e d α
  have hq : Function.Surjective q := coordinateRestriction_surjective e d α hc
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  obtain ⟨S, hS⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker q.toAlgHom.toRingHom)
  let V := finiteSubcomodule (R := R) S
  obtain ⟨hfg, hSV, hV⟩ := finiteSubcomodule_spec (R := R) S
  have : Module.Finite R V := Module.Finite.iff_fg.mpr hfg
  have : IsTorsionFree R V :=
    Function.Injective.moduleIsTorsionFree V.subtype Subtype.val_injective (fun _ _ => rfl)
  obtain ⟨N, r, b, s, hker⟩ := exists_kernel_basis (q.toLinearMap ∘ₗ V.subtype)
  let σ : MatrixRepresentation (Corepresented.groupScheme F e) (Fin N) :=
    toGLHom e (coefficientMatrix b hV) (comul_coefficientMatrix b hV)
      (counit_coefficientMatrix b hV)
  refine ⟨N, r, s, exteriorRepresentation N r R σ, ?_⟩
  intro T x
  let A := ((algΓ R).obj T).unop
  let f : B →ₐ[R] A := (e.homEquiv.symm (Corepresented.pointsEquiv F e T x)).hom
  have hm : (σ.pointMatrix T x : Matrix (Fin N) (Fin N) Γ(T.left, ⊤)) =
      ((coefficientMatrix b hV).map f : Matrix (Fin N) (Fin N) Γ(T.left, ⊤)) := by
    have hh : σ.pointMatrix T x =
        (toGL e (coefficientMatrix b hV) (comul_coefficientMatrix b hV)
          (counit_coefficientMatrix b hV)).app A (Corepresented.pointsEquiv F e T x) :=
      Corepresented.groupSchemeMap_points e (GeneralLinear.corepresentableBy (Fin N) R) _ x
    rw [hh]
    rfl
  rw [exteriorRepresentation_pointMatrix, exteriorGL_basisLine_iff,
    matrix_preserves_coordinateSpan_iff, hm]
  exact (mem_range_iff_coordinate_factors e d α T x).trans
    (factors_iff_block_zero q b s.toEmbedding hV hker hq S hS hSV f)

end Representations

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A flat closed subgroup of a flat affine group of finite type over a PID is the
stabilizer of a coordinate line on every scheme test. -/
theorem exists_line_of_pid {R : CommRingCat.{u}} [IsDomain R] [IsPrincipalIdealRing R]
    (G : GroupScheme (Spec R)) [Flat G.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (H : GroupScheme (Spec R)) [Flat H.X.hom]
    (i : H ⟶ G) (hc : IsClosedSubgroup i) :
    ∃ (n : ℕ) (j : Fin (n + 1)) (ρ : MatrixRepresentation G (Fin (n + 1))),
      ∀ (T : Over (Spec R)) (x : T ⟶ G.X),
        x ∈ (SubgroupFunctor.range i).carrier T ↔
          ∃ u : Γ(T.left, ⊤)ˣ,
            (ρ.pointMatrix T x : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(T.left, ⊤)) *ᵥ
                Pi.single j 1 =
              (u : Γ(T.left, ⊤)) • (Pi.single j (1 : Γ(T.left, ⊤)) :
                Fin (n + 1) → Γ(T.left, ⊤)) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion i.hom.hom.left := hc
  have : IsAffine H.X.left := isAffine_of_isAffineHom i.hom.hom.left
  obtain ⟨⟨B⟩, ⟨jG⟩⟩ := (essImage_algSpec (G := G.X)).mpr inferInstance
  obtain ⟨⟨C⟩, ⟨jH⟩⟩ := (essImage_algSpec (G := H.X)).mpr inferInstance
  have : Algebra.FiniteType R B := AffineCorepresentation.finiteType_of_iso (op B) jG
  have : Module.Flat R B := flat_of_iso (op B) jG
  have : Module.Flat R C := flat_of_iso (op C) jH
  obtain ⟨N, r, s, ρ, hρ⟩ := exists_corepresented_line_of_pid
    (corepresentableBy G jG) (corepresentableBy H jH) (affineMapNat i)
    (modelMap_isClosedSubgroup jG jH i hc)
  let J := Set.powersetCard (Fin N) r
  let t : J := Set.powersetCard.ofFinEmbEquiv s
  have : Nonempty J := ⟨t⟩
  have hpos : 0 < Fintype.card J := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hpos)
  let e : J ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  refine ⟨n, e t, (reindexRepresentation e R ρ).restrict (modelIso G jG).inv, ?_⟩
  intro T x
  rw [MatrixRepresentation.pointMatrix_restrict, reindexRepresentation_pointMatrix,
    reindexGL_basisLine_iff, ← hρ T]
  change x ∈ (SubgroupFunctor.range i).carrier T ↔
    x ≫ (modelIso G jG).inv.hom.hom ∈ (SubgroupFunctor.range (modelMap jG jH i)).carrier T
  rw [modelMap_mem_range_iff jG jH i, modelIso_inv_hom_hom jG]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Langlands.GroupScheme.IntegralLinearEmbedding

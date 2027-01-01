import Langlands.Stabilization.Descent.UnitaryCentralizer
import Langlands.Stabilization.Descent.UnitaryTransportProof
import Langlands.Stabilization.TwistedElliptic.MWNeutral
import Langlands.GroupScheme.CliffordSpin.ScalarNormOneConnectedness
import Langlands.GroupScheme.AffinePointComparison
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Torus.SolvableFixedAlgClosedCore
import Langlands.GroupScheme.SpecialLinearPointTopology

/-! # The full twisted centralizer at the unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Matrix hiding J
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.TwistedConjugacy
open TwistedElliptic TwistedElliptic.Centralizer
open TwistedElliptic.SpecialPrenormRealization (model coord coord_injective)
open GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace UnitaryOrbit

local notation "k₀" => CommRingCat.of K
local notation "pt" => Over.mk (𝟙 (Spec k₀))
local notation "k₁" => CommAlgCat.of K K

namespace OrthogonalImage

open GroupScheme.Quaternionic GroupScheme.OrthogonalMatrix

local notation "τ" => FirstKindInvolution.scalar K
local notation "Form" => FirstKindInvolution.QuadraticForms τ (Fin 4)
variable (q : Form)
local notation "SO" => FirstKindInvolution.normOneIsometryGroup τ q
local notation "ιSO" => FirstKindInvolution.normOneIsometryGroupι τ q

private def mat (A : CommAlgCat k₀) : (SO).affinePoints A →* GL (Fin 4) A :=
  (scalarMatrixPoint q A).comp ((SO).affinePointsTarget ιSO A)

private theorem det_mat (A : CommAlgCat k₀) (x : (SO).affinePoints A) :
    GeneralLinearGroup.det (mat q A x) = 1 :=
  (mem_range_scalarNormOne_affine_iff q A (x ≫ (ιSO).hom.hom)).mp
    (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)

private def sl (A : CommAlgCat k₀) : (SO).affinePoints A →* Matrix.SpecialLinearGroup (Fin 4) A where
  toFun x := ⟨(mat q A x).val, congrArg Units.val (det_mat q A x)⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (mat q A)))
  map_mul' x y := Subtype.ext (congrArg Units.val (map_mul (mat q A) x y))

private theorem sl_map {A B : CommAlgCat k₀} (f : A ⟶ B) (x : (SO).affinePoints A) :
    sl q B ((SO).affinePointMap f x) = Matrix.SpecialLinearGroup.map f.hom.toRingHom (sl q A x) := by
  apply Subtype.ext
  change (scalarMatrixPoint q B (((algSpec k₀).map f.op ≫ x) ≫ (ιSO).hom.hom)).val = _
  rw [Category.assoc]
  exact congrArg Units.val (scalarMatrixPoint_naturality q f (x ≫ (ιSO).hom.hom))

local notation "E" => SpecialLinear.affinePointsEquiv (Fin 4) k₀

private def slNat : (SO).affinePointFunctor ⟶ (model K).affinePointFunctor where
  app A := GrpCat.ofHom ((E A).symm.toMonoidHom.comp (sl q A))
  naturality {A B} f := by
    ext x
    change (E B).symm (sl q B ((SO).affinePointMap f x)) =
      (algSpec k₀).map f.op ≫ (E A).symm (sl q A x)
    rw [sl_map]
    apply (E B).injective
    rw [MulEquiv.apply_symm_apply]
    unfold SpecialLinear.affinePointsEquiv
    erw [Corepresented.affinePointsEquiv_naturality]
    exact congrArg (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
      ((E A).apply_symm_apply _).symm

local instance : IsAffineHom (SO).X.hom :=
  (FirstKindInvolution.isClosedSubgroup_normOneIsometryAmbientι τ q).isAffineHom
local instance : LocallyOfFiniteType (SO).X.hom :=
  (FirstKindInvolution.isClosedSubgroup_normOneIsometryAmbientι τ q).locallyOfFiniteType
local instance : IsAffine (SO).X.left := isAffine_of_isAffineHom (SO).X.hom
local instance : IsAffine (model K).X.left := SpecialLinear.isAffine_groupScheme _ _

private def incl : SO ⟶ model K := AffinePointComparison.map (slNat q)

private theorem coord_eq (x : rationalPoints (model K)) :
    coord x = (E k₁ (rationalCoeffEquiv K (model K) x)).val := by
  ext i j
  change (Scheme.ΓSpecIso k₀).hom (SpecialLinear.pointsEquiv (Fin 4) k₀ pt x i j) =
    E k₁ (rationalCoeffEquiv K (model K) x) i j
  rw [SpecialLinear.affinePointsEquiv_entry_evaluation, SpecialLinear.pointsEquiv_apply_apply]
  unfold GroupScheme.affinePointEvaluation
  rw [rationalCoeffEquiv_left]
  rfl

private theorem coord_incl (x : rationalPoints SO) :
    coord (rationalPoints.map (incl q) x) = (mat q k₁ (rationalCoeffEquiv K SO x)).val := by
  rw [coord_eq, rationalCoeffEquiv_map, affinePointsTarget_apply, incl, AffinePointComparison.map_points]
  change (E k₁ ((E k₁).symm (sl q k₁ _))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

private theorem image (x : rationalPoints (model K)) :
    x ∈ (SubgroupFunctor.range (incl q)).carrier pt ↔
      specialOrthogonal ((τ).polar q) (coord x) := by
  have hmap : ((τ).polar q).map (algebraMap K (k₁)) = (τ).polar q := rfl
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    change specialOrthogonal _ (coord (rationalPoints.map (incl q) y))
    refine ⟨SpecialPrenormRealization.coord_det _, ?_⟩
    rw [coord_incl]
    have h := scalarMatrixPoint_preserves q k₁ ((rationalCoeffEquiv K SO y) ≫ (ιSO).hom.hom)
    rw [hmap] at h
    exact h
  · rintro ⟨hd, hB⟩
    let u := GeneralLinearGroup.mkOfDetNeZero (coord x) (by rw [hd]; exact one_ne_zero)
    obtain ⟨a, ha⟩ := exists_scalarMatrixPoint_eq q k₁ u (by rw [hmap]; exact hB)
    have hm : a ∈ (SubgroupFunctor.range ιSO).carrier _ := by
      rw [mem_range_scalarNormOne_affine_iff, MonoidHom.comp_apply, ha]
      exact Units.ext hd
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hm
    obtain ⟨z, rfl⟩ := (rationalCoeffEquiv K SO).surjective y
    refine SubgroupFunctor.mem_range.mpr ⟨z, ?_⟩
    change rationalPoints.map (incl q) z = x
    apply coord_injective
    rw [coord_incl]
    exact congrArg Units.val ha

private theorem connected_aux {H : GroupScheme (Spec k₀)} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (i : H ⟶ model K) (hi : IsClosedSubgroup i) (hq : (τ).IsNondegenerateQuadratic q)
    (h : (SubgroupFunctor.range (incl q)).carrier pt = (SubgroupFunctor.range i).carrier pt) :
    ConnectedSpace H.X.left := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : ConnectedSpace (SO).X.left := CliffordSpin.connectedSpace_scalarNormOne q hq
  have : IsReduced (SO).X.left := AffineCartierSmoothProof.isReduced _
  let f := SubgroupFunctor.factorOfAlgClosedPoints hi h.le
  have hf : f ≫ i = incl q := SubgroupFunctor.factorOfAlgClosedPoints_comp hi h.le
  let b := IdentityComponent.factor H f
  have hb : b ≫ identityComponentι H ≫ i = incl q := by
    rw [← Category.assoc, show b ≫ identityComponentι H = f from
      IdentityComponent.factor_identityComponentι H f, hf]
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  apply IdentityComponent.connectedSpace_of_forall_mem_range
  intro y
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp
    (h.ge (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩ :
      y ≫ i.hom.hom ∈ (SubgroupFunctor.range i).carrier pt))
  refine SubgroupFunctor.mem_range.mpr ⟨x ≫ b.hom.hom, (cancel_mono i.hom.hom).mp ?_⟩
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hb, hx]

private theorem connected {H : GroupScheme (Spec k₀)} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (i : H ⟶ model K) (hi : IsClosedSubgroup i) (B : Mat) (hs : Bᵀ = B) (hu : IsUnit B)
    (h : ∀ x : rationalPoints (model K), x ∈ (SubgroupFunctor.range i).carrier pt ↔
      specialOrthogonal B (coord x)) : ConnectedSpace H.X.left := by
  let q' : Form := Submodule.Quotient.mk ((2 : K)⁻¹ • B : Mat)
  have hp : (τ).polar q' = B := by
    change (2 : K)⁻¹ • B + ((2 : K)⁻¹ • B)ᵀ = B
    rw [Matrix.transpose_smul, hs, ← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hq : (τ).IsNondegenerateQuadratic q' := by
    change IsUnit ((τ).polar q')
    rwa [hp]
  apply connected_aux q' i hi hq
  ext x
  rw [image, hp, h]

end OrthogonalImage

private theorem connected_orthogonal {H G : GroupScheme (Spec k₀)} [Smooth H.X.hom]
    [IsAffineHom H.X.hom] (i : H ⟶ G) (hi : IsClosedSubgroup i) (e : G ≅ model K)
    (B : Mat) (hs : Bᵀ = B) (hu : IsUnit B)
    (h : ∀ x : rationalPoints G, x ∈ (SubgroupFunctor.range i).carrier pt ↔
      specialOrthogonal B (coord (rationalPoints.map e.hom x))) : ConnectedSpace H.X.left := by
  apply OrthogonalImage.connected _ (hi.comp_iso e) B hs hu
  intro y
  obtain ⟨x, rfl⟩ := (rationalPoints.mapEquiv e).surjective y
  rw [rationalPoints.mapEquiv_apply, ← h]
  have he : (SubgroupFunctor.range i).IsRepresentedBy i := by
    have : IsClosedImmersion i.hom.hom.left := hi
    exact ⟨Over.mono_of_mono_left _, rfl⟩
  rw [(he.comp_iso e).2, SubgroupFunctor.mem_comap, rationalPoints.map_apply, Category.assoc,
    ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

private theorem neutral_range {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left] (i : H ⟶ G) :
    SubgroupFunctor.range (identityComponentι H ≫ i) = SubgroupFunctor.range i := by
  refine le_antisymm (SubgroupFunctor.range_le_of_factor (identityComponentι H) rfl) ?_
  apply SubgroupFunctor.range_le_of_factor (IdentityComponent.factor H (𝟙 H))
  rw [IdentityComponent.factor_identityComponentι_assoc, Category.id_comp]

private theorem unit_P : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [P, Matrix.det_diagonal, Fin.prod_univ_succ]

namespace Chart

open StableIndexCount
variable (C : Chart)

theorem geomFull_image : C.ρ '' (geomFull C.hG C.θ 1 : Set (Geom C.G)) =
    {X | specialOrthogonal P X} := by
  ext X
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨C.det t, (C.full t).mp ht⟩
  · rintro ⟨hd,hX⟩
    obtain ⟨t,rfl⟩ := C.onto X hd
    exact ⟨t,(C.full t).mpr hX,rfl⟩

private theorem geometric_mem (x : rationalPoints (overClosure C.G)) :
    x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure ℚ)).map
      C.Z.hom)).carrier pt ↔ geomEquiv C.G x ∈ geomFull C.hG C.θ 1 := by
  have hmap (z : rationalPoints (overClosure C.Z.group)) :
      geomEquiv C.G (rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure ℚ)).map
        C.Z.hom) z) = GaloisH1.onPoints C.Z.hom (geomEquiv C.Z.group z) :=
    baseChangeCoeffEquiv_map ℚ K C.Z.hom z
  rw [SubgroupFunctor.mem_range, mem_geomFull_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (hmap z).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (geomEquiv C.Z.group).surjective z
    exact ⟨w, (geomEquiv C.G).injective ((hmap w).trans hz)⟩

/-- Connectedness is checked after base change on the actual closed subgroup of SL₄. -/
theorem connected_full : ConnectedSpace C.Z.group.X.left := by
  apply connectedSpace_of_baseChange (toAlgebraicClosure ℚ)
  refine connected_orthogonal _ (C.Z.closed.baseChange (toAlgebraicClosure ℚ)) C.e P
    (by simp [P]) unit_P ?_
  intro x
  have hm := C.matrix (geomEquiv C.G x)
  rw [MulEquiv.symm_apply_apply] at hm
  rw [geometric_mem, C.full, ← hm]
  exact ⟨fun h => ⟨C.det _,h⟩, And.right⟩

theorem geomNeutral_eq_full :
    (GaloisH1.onPoints (identityComponentι C.Z.group ≫ C.Z.hom)).range =
      geomFull C.hG C.θ 1 := by
  have := C.connected_full
  exact congrArg (fun A : SubgroupFunctor C.G => A.carrier
    ((algSpec (CommRingCat.of ℚ)).obj (Opposite.op (CommAlgCat.of ℚ K)))) (neutral_range C.Z.hom)

theorem geomStable_eq_full : geomStable C.hG C.θ 1 = geomFull C.hG C.θ 1 := by
  refine le_antisymm (geomStable_le_geomFull _ _ _) ?_
  rw [← C.geomNeutral_eq_full]
  exact neutral_le_stable C.hG C.θ 1 _

theorem neutralPoints_eq_full : neutralPoints C.Z.hom = (rationalTwist C.θ).centralizer 1 := by
  have := C.connected_full
  rw [← (schemeCentralizer C.G C.θ 1 C.Z.group C.Z.hom C.Z.represents).1]
  exact congrArg (fun A : SubgroupFunctor C.G => A.carrier (Over.mk (𝟙 _))) (neutral_range C.Z.hom)

theorem stablePoints_eq_full :
    stablePoints C.hG C.θ 1 = (rationalTwist C.θ).centralizer 1 := by
  ext y
  rw [← geometricPoint_mem_geomFull_iff C.hG, ← C.geomStable_eq_full]
  exact ⟨geometricPoint_mem_geomStable _ _ _, mem_stablePoints_of_geometricPoint _ _ _⟩

private theorem counts : iota C.hG C.θ 1 = 1 ∧ tildeIota C.hG C.θ 1 = 1 ∧ j C.hG C.θ 1 = 1 := by
  have : Subsingleton (FixedComponents C.hG C.θ 1) := by
    refine ⟨fun c d => fixed_ext ?_⟩
    rw [← rep_mk c, ← rep_mk d]
    apply mk_eq_of_rel
    rw [C.geomStable_eq_full]
    exact Subgroup.mul_mem _ (rep_mem d) (Subgroup.inv_mem _ (rep_mem c))
  have hone : IsStableTransporter C.hG C.θ 1 1 := fun σ => by
    rw [TwistedConjugacy.boundary, smul_one, inv_one, mul_one]
    exact (geomStable C.hG C.θ 1).one_mem
  have : Nonempty (FixedComponents C.hG C.θ 1) :=
    ⟨mkFixed 1 hone (geomFull C.hG C.θ 1).one_mem⟩
  have ht : tildeIota C.hG C.θ 1 = 1 := Nat.card_unique
  have he := (stableIndexCount C.hG C.θ 1).2.2.2.1
  rw [ht, eq_comm] at he
  exact ⟨Nat.eq_one_of_mul_eq_one_right he, ht, Nat.eq_one_of_mul_eq_one_left he⟩

private theorem P_fixed (σ : Gal ℚ) : P.map σ = P := by
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp [P]
  · simp [P, h]

theorem action_full (t : Geom C.G) (ht : t ∈ geomFull C.hG C.θ 1) (σ : Gal ℚ) :
    C.ρ (σ • t) = (C.ρ t).map σ := by
  by_cases h : outer C.a σ
  · have hu : IsUnit ((C.ρ t).map σ)ᵀ := by
      have hd : ((C.ρ t).map σ).det = 1 :=
        (σ.map_det (C.ρ t)).symm.trans (by rw [C.det, map_one])
      rw [Matrix.isUnit_iff_isUnit_det, det_transpose, hd]
      exact isUnit_one
    have hmap (X Y : Mat) : (X * Y).map σ = X.map σ * Y.map σ :=
      σ.toRingHom.mapMatrix.map_mul X Y
    have he := congrArg (fun X : Mat => X.map σ) ((C.full t).mp ht)
    rw [hmap, hmap, P_fixed] at he
    exact unit_P.mul_right_cancel (hu.mul_right_cancel (((C.action σ t).2 h).trans he.symm))
  · exact (C.action σ t).1 h

theorem rational_image :
    (C.ρ ∘ geometricPoint) '' ((rationalTwist C.θ).centralizer 1 : Set (rationalPoints C.G)) =
      {X | overQ X ∧ specialOrthogonal P X} := by
  have := C.hG.isAffineHom
  have : IsAffine C.G.X.left := isAffine_of_isAffineHom C.G.X.hom
  ext X
  constructor
  · rintro ⟨r, hr, rfl⟩
    have ht := (geometricPoint_mem_geomFull_iff C.hG C.θ 1 r).mpr hr
    refine ⟨fun i j => ?_, C.det _, (C.full _).mp ht⟩
    have h : C.ρ (geometricPoint r) i j ∈ Set.range (algebraMap ℚ K) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      have e := C.action_full _ ht σ
      rw [geometricPoint_smul] at e
      exact congrFun (congrFun e.symm i) j
    obtain ⟨a,ha⟩ := h
    exact ⟨a, by simpa using ha.symm⟩
  · rintro ⟨hr,hX⟩
    obtain ⟨t,ht,rfl⟩ := C.geomFull_image.ge (show X ∈ {X | specialOrthogonal P X} from hX)
    have hfix : ∀ σ : Gal ℚ, σ • t = t := by
      intro σ
      apply C.injective
      rw [C.action_full t ht]
      ext i j
      obtain ⟨a, ha⟩ := hr i j
      simp [ha]
    obtain ⟨r,rfl⟩ := exists_geometricPoint hfix
    exact ⟨r, (geometricPoint_mem_geomFull_iff C.hG C.θ 1 r).mp ht, rfl⟩

private theorem noncommuting :
    ∃ t u, t ∈ geomFull C.hG C.θ 1 ∧ u ∈ geomFull C.hG C.θ 1 ∧ ¬ Commute t u := by
  let w : Mat := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hd : specialOrthogonal P d := by
    constructor
    · simp [d, Matrix.det_diagonal, Fin.prod_univ_succ]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [d, P, Matrix.mul_apply, Fin.sum_univ_succ]
  have hw : specialOrthogonal P w := by
    constructor
    · simp [w, det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [w, P, Matrix.mul_apply, Fin.sum_univ_succ, vecMul_diagonal]
  obtain ⟨t,ht,et⟩ := C.geomFull_image.ge (show d ∈ {X | specialOrthogonal P X} from hd)
  obtain ⟨u,hu,eu⟩ := C.geomFull_image.ge (show w ∈ {X | specialOrthogonal P X} from hw)
  refine ⟨t,u,ht,hu,fun h => ?_⟩
  have he := congrArg C.ρ h.eq
  rw [map_mul, map_mul, et, eu] at he
  have hh := congrFun (congrFun he 0) 1
  norm_num [w, d, diagonal_mul, mul_diagonal] at hh

private theorem unit_S : IsUnit S := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [S, det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]

private theorem unit_J : IsUnit J := by
  refine IsUnit.mul ?_ unit_S
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [d, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem translated_gram {x : Geom C.L.group} (hx : C.m x = g C.a) :
    C.m (C.q x) * J = S := by
  rw [C.m_q_of_m_eq_g hx]
  exact (unitaryTransport.1 C.a C.fourth).2.2.2.2

private theorem translated_full {q : Geom C.L.group} (hq : C.m q * J = S) (t : Geom C.L.group) :
    q * geomAut C.L.twist t = t * q ↔ specialOrthogonal S (C.m t) := by
  have hp : C.m (geomAut C.L.twist t) * J * (C.m t)ᵀ = J := C.pinned t
  have he : C.m (q * geomAut C.L.twist t) * J * (C.m t)ᵀ = S := by
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc _ J, hp, hq]
  have hr : C.m (t * q) * J * (C.m t)ᵀ = C.m t * S * (C.m t)ᵀ := by
    rw [map_mul, mul_assoc _ _ J, hq]
  have hd := C.det_m t
  constructor
  · intro h
    rw [h, hr] at he
    exact ⟨hd, he⟩
  · rintro ⟨-,h⟩
    have hu : IsUnit (C.m t)ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, det_transpose, hd]
      exact isUnit_one
    exact C.m_injective (unit_J.mul_right_cancel (hu.mul_right_cancel (he.trans (hr.trans h).symm)))

private theorem transported_coord (t : rationalPoints (overClosure C.L.group)) :
    C.m (geomEquiv C.L.group t) = coord (rationalPoints.map (C.D.groupIso.symm ≪≫ C.e).hom t) := by
  change C.ρ ((geomIso C.D.groupIso).symm _) = _
  rw [C.matrix, SpecialPrenormRealization.map_composite]
  simp only [geomIso, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.symm_apply_apply, rationalPoints.mapEquiv_symm, rationalPoints.mapEquiv_apply]

/-- The connected centralizer in the pinned chart is the special orthogonal locus of S. -/
theorem mem_connectedPoints_iff {x : Geom C.L.group} (hx : C.m x = g C.a) (t : Geom C.L.group) :
    t ∈ C.L.connectedPoints (C.q x) ↔ specialOrthogonal S (C.m t) := by
  let Z' := MW.Neutral.C C.L (C.q x)
  have hmem (z : rationalPoints (overClosure C.L.group)) :
      z ∈ (SubgroupFunctor.range Z'.hom).carrier pt ↔
        specialOrthogonal S (C.m (geomEquiv C.L.group z)) :=
    (MW.Neutral.full_iff _ _ z).trans (C.translated_full (C.translated_gram hx) _)
  have : ConnectedSpace Z'.group.X.left := by
    apply connected_orthogonal _ Z'.closed (C.D.groupIso.symm ≪≫ C.e) S _ unit_S
    · intro z
      rw [← transported_coord, hmem]
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨z,rfl⟩ := (geomEquiv C.L.group).surjective t
  rw [← hmem, ← neutral_range]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain rfl := (geomEquiv C.L.group).injective he
    exact hy
  · intro hz
    exact ⟨z,hz,rfl⟩

end Chart
end UnitaryOrbit

/-- The centralizer at the rational identity, in both charts, and its indices. -/
theorem unitaryCentralizer : UnitaryCentralizerStatement := by
  intro C
  have index_one {A B : Subgroup (rationalPoints C.G)} (h : A = B) :
      (A.subgroupOf B).index = 1 := by rw [h, Subgroup.subgroupOf_self, Subgroup.index_top]
  exact ⟨C.connected_full, C.geomStable_eq_full, C.geomNeutral_eq_full, C.geomFull_image,
    C.action_full, fun _ => C.mem_connectedPoints_iff, C.noncommuting, C.rational_image,
    C.stablePoints_eq_full, C.neutralPoints_eq_full,
    index_one (C.neutralPoints_eq_full.trans C.stablePoints_eq_full.symm),
    index_one C.neutralPoints_eq_full, index_one C.stablePoints_eq_full, C.counts⟩

end Langlands.Stabilization.Descent

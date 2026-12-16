import Langlands.Geometry.FormalGroup.DieudonneKernelOrderStatement
import Langlands.Geometry.FormalGroup.PDivisibleSplitHeight

/-! # Order of the kernel from the contravariant integral lattice -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme.AffineCoordinates Langlands.GroupScheme.Cartier.FiniteDual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.FiniteDieudonneRealization

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "PG" => FinitePGroupScheme p k

private def quotientModule {M N : FiniteDieudonneModule p k} (g : M.Hom N) :
    FiniteDieudonneModule p k where
  X := N.X ⧸ LinearMap.range g.val
  finiteLength := N.finiteLength.of_surjective (LinearMap.range g.val).mkQ_surjective
  F := (LinearMap.range g.val).mapQ (LinearMap.range g.val) N.F (by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.F x, g.property.1 x⟩)
  V := (LinearMap.range g.val).mapQ (LinearMap.range g.val) N.V (by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.V x, g.property.2 x⟩)
  FV := by
    intro z
    obtain ⟨x, rfl⟩ := (LinearMap.range g.val).mkQ_surjective z
    exact (congrArg (LinearMap.range g.val).mkQ (N.FV x)).trans (map_smul _ _ _)
  VF := by
    intro z
    obtain ⟨x, rfl⟩ := (LinearMap.range g.val).mkQ_surjective z
    exact (congrArg (LinearMap.range g.val).mkQ (N.VF x)).trans (map_smul _ _ _)

variable (D : FiniteDieudonneRealization p k)

private theorem exists_projection {T U : PG} (g : T.G ⟶ U.G) :
    ∃ (Z : PG) (i : Z.G ⟶ T.G), i ≫ g = 0 ∧
      LinearMap.ker (D.mapHom Z T i).val = LinearMap.range (D.mapHom T U g).val := by
  let φ := D.mapHom T U g
  let L := LinearMap.range φ.val
  obtain ⟨Z, e, he⟩ := D.essentiallySurjective (quotientModule φ)
  let q : (D.obj T).X →ₗ[W] (D.obj Z).X := e.symm.toLinearMap.comp L.mkQ
  have hq (x) : e (q x) = L.mkQ x := e.apply_symm_apply _
  have hi : (D.obj T).Intertwines (D.obj Z) q := by
    constructor
    · intro x
      apply e.injective
      rw [hq, ← LinearEquiv.coe_coe, he.1, LinearEquiv.coe_coe, hq]
      rfl
    · intro x
      apply e.injective
      rw [hq, ← LinearEquiv.coe_coe, he.2, LinearEquiv.coe_coe, hq]
      rfl
  obtain ⟨i, hi⟩ := (D.mapHom Z T).surjective ⟨q, hi⟩
  have hk : LinearMap.ker (D.mapHom Z T i).val = L := by
    rw [hi]
    change LinearMap.ker q = L
    ext x
    rw [LinearMap.mem_ker, ← e.map_eq_zero_iff, hq, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  refine ⟨Z, i, D.map_ext (T := Z) (U := U) ?_, hk⟩
  intro x
  rw [D.map_comp Z T, map_zero, LinearMap.comp_apply]
  exact LinearMap.mem_ker.mp (hk.symm ▸ (show (D.mapHom T U g).val x ∈ L from ⟨x,rfl⟩))

private def finiteKernel {T U : PG} (g : T.G ⟶ U.G) : PG := by
  let X := CommGroupScheme.kernel g
  have : IsFinite (g.toMul.hom.hom.left ≫ U.G.X.hom) := by rw [Over.w]; infer_instance
  let : IsFinite g.toMul.hom.hom.left := IsFinite.of_comp _ U.G.X.hom
  let : IsFinite X.X.hom := MorphismProperty.of_isPullback
    (GroupScheme.kernel_isPullback_scheme g.toMul) (inferInstance : IsFinite g.toMul.hom.hom.left)
  refine { G := X, finite := inferInstance, flat := inferInstance, fp := inferInstance,
           killed := ?_ }
  obtain ⟨n, hn⟩ := T.killed
  refine ⟨n, CommGroupScheme.kernel_hom_ext g ?_⟩
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp,
    ← Category.comp_id (CommGroupScheme.kernelι g), ← Preadditive.comp_nsmul, hn, comp_zero]

private theorem kernel_exact {T U : PG} (g : T.G ⟶ U.G) :
    let K := finiteKernel (T := T) (U := U) g
    let q := (D.mapHom K T (CommGroupScheme.kernelι g)).val
    Function.Surjective q ∧ LinearMap.ker q = LinearMap.range (D.mapHom T U g).val := by
  intro K q
  let i : K.G ⟶ T.G := CommGroupScheme.kernelι g
  constructor
  · obtain ⟨Z, j, hj, he⟩ := D.exists_projection (T := K) (U := T) i
    have hj' : j = 0 := CommGroupScheme.kernel_hom_ext g (hj.trans (zero_comp).symm)
    rw [hj', map_zero] at he
    intro y
    change y ∈ LinearMap.range (D.mapHom K T i).val
    rw [← he]
    exact LinearMap.mem_ker.mpr rfl
  apply le_antisymm
  · obtain ⟨Z, j, hj, he⟩ := D.exists_projection (T := T) (U := U) g
    let l : Z.G ⟶ K.G := CommGroupScheme.kernelLift g j hj
    rw [← he, ← CommGroupScheme.kernelLift_ι g j hj, D.map_comp Z K T]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, show (D.mapHom K T i).val x = 0 from hx, map_zero]
  · rintro _ ⟨x,rfl⟩
    change (D.mapHom K T (CommGroupScheme.kernelι g)).val ((D.mapHom T U g).val x) = 0
    rw [← LinearMap.comp_apply, ← D.map_comp, CommGroupScheme.kernelι_comp, map_zero]
    rfl

private theorem rank_eq (T : PG) (x : Spec (CommRingCat.of k)) :
    T.G.X.hom.finrank x = p ^ (Module.length W (D.obj T).X).toNat := by
  let A := hopfAlgebra T.G.toGrp
  let : Module.Finite k A := hopfAlgebra_finite T.G.toGrp
  let e := hopfSpecIso T.G.toGrp
  let f := e.hom.hom.hom
  let : IsIso f := (Grp.forget _).map_isIso e.hom
  let : IsIso f.left := (Over.forget _).map_isIso f
  have h : f.left ≫ T.G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) := Over.w f
  rw [← Scheme.Hom.finrank_comp_left_of_isIso f.left T.G.X.hom, h,
    Scheme.Hom.finrank_SpecMap_algebraMap, ← D.order_eq T x]
  exact (congrFun (Module.rankAtStalk_eq_of_equiv
    (sectionsCoordinateEquiv T.G).toLinearEquiv) x).symm

/-- The scheme order at any level killing the integral cokernel. -/
theorem kernelOrder : KernelOrderStatement.{u} := by
  intro p hp k hk hc hperf D G H f n hn x
  let T := level G n
  let U := level H n
  let K := finiteKernel (T := T) (U := U) (f.app n)
  let q := (D.mapHom K T (CommGroupScheme.kernelι (f.app n))).val
  let r := q.comp ((D.system G).ev n)
  obtain ⟨hs, hq⟩ := D.kernel_exact (T := T) (U := U) (f.app n)
  have hr : LinearMap.ker r = LinearMap.range (D.pull f).val := by
    ext y
    change q ((D.system G).ev n y) = 0 ↔ _
    rw [← LinearMap.mem_ker, show LinearMap.ker q = _ from hq]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨a,rfl⟩ := (D.system H).ev_surjective n z
      have h0 : (D.system G).ev n (y - (D.pull f).val a) = 0 := by
        rw [map_sub, D.ev_pull, sub_eq_zero]
        exact hz.symm
      obtain ⟨b,hb⟩ := ((D.system G).ev_eq_zero_iff n _).mp h0
      have hmem := hn b
      rw [hb] at hmem
      exact (sub_add_cancel y ((D.pull f).val a)) ▸
        (LinearMap.range (D.pull f).val).add_mem hmem (LinearMap.mem_range_self _ a)
    · rintro ⟨a,rfl⟩
      exact ⟨(D.system H).ev n a, rfl⟩
  let e := LinearMap.quotKerEquivOfSurjective r (hs.comp ((D.system G).ev_surjective n))
  change K.G.X.hom.finrank x = _
  rw [D.rank_eq, ← e.length_eq, hr]

end Langlands.FiniteDieudonneRealization

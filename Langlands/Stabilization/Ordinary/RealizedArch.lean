import Langlands.Stabilization.Ordinary.RealizedCompactSupport
import Langlands.Stabilization.Ordinary.HeightHecke
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Stabilization.Geometric.HeightInsertionProof
import Langlands.Stabilization.Geometric.LeviLocalIwasawa

/-! # The archimedean compact subgroup from the ordinary transfer levels -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.RealizedTests

section Product

variable {I : Type*} {X : I → Type*} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
  {K : ∀ i, Subgroup (X i)} {D : Subgroup (∀ i, X i)}

private theorem compact_product (hle : Subgroup.pi Set.univ K ≤ D)
    (hc : ∀ i, IsCompact (K i : Set (X i))) :
    IsCompact ((Subgroup.pi Set.univ K).subgroupOf D : Set D) := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' ((Subgroup.pi Set.univ K).subgroupOf D : Set D) =
      (Subgroup.pi Set.univ K : Set (∀ i, X i)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x, hle hx⟩, hx, rfl⟩
  rw [he]
  exact isCompact_univ_pi hc

private theorem coordinate_mem (hle : Subgroup.pi Set.univ K ≤ D)
    (H : Subgroup D) (hc : IsCompact (H : Set D))
    (hin : (Subgroup.pi Set.univ K).subgroupOf D ≤ H) (i : I)
    (hmax : ∀ L : Subgroup (X i), IsCompact (L : Set (X i)) → K i ≤ L → L = K i)
    (x : D) (hx : x ∈ H) : x.val i ∈ K i := by
  let e := (Pi.evalMonoidHom X i).comp D.subtype
  have he : Continuous e := (continuous_apply i).comp continuous_subtype_val
  have h : H.map e = K i := by
    apply hmax _ (hc.image he)
    intro k hk
    have hp : Pi.mulSingle i k ∈ Subgroup.pi Set.univ K :=
      (Subgroup.mulSingle_mem_pi i k).mpr (fun _ => hk)
    exact ⟨⟨_, hle hp⟩, hin hp, Pi.mulSingle_eq_same i k⟩
  rw [← h]
  exact ⟨x, hx, rfl⟩

end Product

attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {V : Finset (Place F)} (Lv : TransferLevels G) (Z : GlobalCentralTorus G)

private def archFactor : ∀ v (j : (G.localGroup v).Index),
    Subgroup (((G.localGroup v).component j).points)
  | .inl w, j => Lv.K (.inl w) j
  | .inr _, _ => ⊥

private theorem archFactor_compact (v : Place F) (j : (G.localGroup v).Index) :
    IsCompact (archFactor Lv v j : Set ((G.localGroup v).component j).points) := by
  cases v with
  | inl w => exact Lv.compact (.inl w) j
  | inr p =>
    change IsCompact ({1} : Set ((G.localGroup (.inr p)).component j).points)
    exact isCompact_singleton

private theorem archProduct_le (hV : ∀ w, Sum.inl w ∈ V) (j : G.Indices V) :
    Subgroup.pi Set.univ (fun v : ↥V => archFactor Lv v.val (j v)) ≤ Z.domain V j := by
  obtain ⟨i, rfl⟩ := G.onto V j
  change _ ≤ Z.domain V (G.indices V i)
  rw [Z.domain_indices_explicit V i hV]
  intro x hx
  change G.height V i x ∈ Z.heightImage i
  suffices G.height V i x = 1 by rw [this]; exact one_mem _
  refine Finset.prod_eq_one fun v _ => ?_
  let l := (G.localization v.val).component i
  let k := archFactor Lv v.val ((G.localization v.val).index i)
  let := (G.component i).reductive.isAffineHom
  let := AlgebraicGeometry.isAffine_of_isAffineHom (G.component i).G.X.hom
  have he := G.localHeight_compact i v.val (k.map l.toPlacePoints)
    ((archFactor_compact Lv v.val ((G.localization v.val).index i)).image
      (ComponentLocalization.continuous_toPlacePoints l))
    (x := l.toPlacePoints (x v)) ⟨x v, hx v (Set.mem_univ v), rfl⟩
  exact (congrArg (G.localHeight i v.val)
    (ComponentLocalization.fromPlacePoints_toPlacePoints l (x v))).symm.trans he

/-- The product of the transfer levels at infinity, with all finite coordinates
equal to the identity, viewed inside the central height domain. -/
def archCompact (hV : ∀ w, Sum.inl w ∈ V) : GeometricTests.ArchCompact Z V where
  group j := (Subgroup.pi Set.univ (fun v : ↥V =>
    archFactor Lv v.val (j v))).subgroupOf (Z.domain V j)
  infinity j k p hp := k.property ⟨.inr p, hp⟩ (Set.mem_univ _)
  compact j := compact_product (archProduct_le Lv Z hV j)
    (fun v => archFactor_compact Lv v.val (j v))
  maximal j H hi hc hin := by
    intro x hx
    change ∀ v : ↥V, v ∈ (Set.univ : Set ↥V) → x.val v ∈ archFactor Lv v.val (j v)
    rintro ⟨w | p, hv⟩ _
    · exact coordinate_mem (archProduct_le Lv Z hV j) H hc hin ⟨.inl w, hv⟩
        (Lv.maximal _ ⟨w, rfl⟩ _) x hx
    · exact hi ⟨x, hx⟩ p hv

theorem archCompact_compatible (hV : ∀ w, Sum.inl w ∈ V) :
    LocalLabels.ArchCompatible hV Lv (archCompact Lv Z hV) :=
  fun _ k w => k.property ⟨.inl w, hV w⟩ (Set.mem_univ _)

variable {Z}

/-- Compatibility determines each component subgroup, including the finite coordinates. -/
theorem LocalLabels.ArchCompatible.group_eq {Lv : TransferLevels G}
    {hV : ∀ w, Sum.inl w ∈ V} {K : GeometricTests.ArchCompact Z V}
    (hc : LocalLabels.ArchCompatible hV Lv K) (j : G.Indices V) :
    K.group j = (archCompact Lv Z hV).group j := by
  have h : K.group j ≤ (archCompact Lv Z hV).group j := by
    intro x hx
    change ∀ v : ↥V, v ∈ (Set.univ : Set ↥V) → x.val v ∈ archFactor Lv v.val (j v)
    rintro ⟨w | p, hv⟩ _
    · exact hc j ⟨x, hx⟩ w
    · exact K.infinity j ⟨x, hx⟩ p hv
  exact le_antisymm h (K.maximal j _ ((archCompact Lv Z hV).infinity j)
    ((archCompact Lv Z hV).compact j) h)

/-- A geometric Hecke model for the transfer levels from smoothness of the
elementary tensors. The central height condition and compact support are automatic. -/
def heckeModel (ζ : Z.Character) (hV : ∀ w, Sum.inl w ∈ V)
    (hs : SmoothStatement F G Z ζ Lv V) : HeightRows.HeckeModel Z ζ Lv V hV where
  center := (centralHeight Z).2.2.2 V
  K := archCompact Lv Z hV
  compatible := archCompact_compatible Lv Z hV
  smooth := hs
  compact := compactSupport F G Z ζ Lv V

end Langlands.Stabilization.Ordinary.RealizedTests

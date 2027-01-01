import Langlands.Endoscopy.Classification.LocalReferenceProducts
import Langlands.Endoscopy.Classification.LocalTransposeIndex

/-! The same projected classes generate the overlap tests in both normalizations. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a b c d

namespace LocalGroup
attribute [local instance high] conjugation
variable (L : LocalGroup.{g})

/-- Change only the coefficients in the sum over rational orbits. -/
def scaleOrbits (z : ℂ) (R : L.ConjugacyRow) : L.ConjugacyRow where
  count := R.count
  term j := { R.term j with weight := z * (R.term j).weight }

theorem orbital_scaleOrbits (z : ℂ) (R : L.ConjugacyRow) :
    L.orbital (L.scaleOrbits z R) = z • L.orbital R := by
  unfold orbital Tempered.OrbitRow.value
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_smul z (R.term j).weight (R.term j).integral

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I}

private theorem corr_nonzero (H : B.C.G) : B.correction H ≠ 0 := by
  unfold correction
  split <;> norm_num

namespace Side.PrincipalChart
variable {M : Multiset B.C.Block} {p : B.Side x M} {I : Type g}
    {R : I → (B.group p.key).ConjugacyRow}
    (P : p.PrincipalChart.{u,v,w,i,g,r,o,a,b,c,d} D R)

/-- Absorb the principal correction into the connected test. The extra
coefficient `z` changes the ordered reading only. -/
def onRow (z : ℂ) : p.PrincipalChart.{u,v,w,i,g,r,o,a,b,c,d} D.row
    (fun i => (B.group p.key).scaleOrbits z (R i)) where
  A := P.A
  source := P.source
  target t := B.scale _ (B.correction (B.P p.key).group) (P.target t)
  realizes := by
    intro f t
    let H := (B.P p.key).group
    have cancel (h : B.S.ConnectedTest H) :
        B.scale H (B.correction H)⁻¹ (B.scale H (B.correction H) h) = h := by
      apply Subtype.ext
      change (B.correction H)⁻¹ • (B.correction H •
        (h.val : SchwartzBruhat (B.Y.group H).X)) = h.val
      rw [smul_smul, inv_mul_cancel₀ (corr_nonzero H), one_smul]
    change (D.L p.key).matching (D.L p.key).principal (P.source f)
      (B.scale H (B.correction H)⁻¹ (p.atKey rfl
        (B.scale _ (B.correction H) (P.target t)))) ↔ _
    rw [Side.atKey_scale, cancel]
    exact P.realizes f t
  read δ := (z * B.correction (B.P p.key).group) • P.read δ
  orbital := by
    intro δ t
    rw [LocalGroup.orbital_scaleOrbits, LinearMap.smul_apply, Side.atKey_scale]
    change z • (B.group p.key).orbital (R δ)
      (B.correction (B.P p.key).group • ((p.atKey rfl (P.target t)).val :
        SchwartzBruhat (B.group p.key).X)) = _
    rw [map_smul, P.orbital, LinearMap.smul_apply, mul_smul]

end Side.PrincipalChart

namespace Transfers.ReferenceChart
open OrderedCuts
variable (C : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s)

/-- The full source is unchanged. Put the tensor correction on the
positive factor, as in `Transfers.splitChart`. -/
def rowOrbits : LocalGroup.OrderedOrbits (B.group x)
    (B.group (D.choice x s).pos.key) (B.group (D.choice x s).neg.key) where
  Regular := C.O.Regular
  source := C.O.source
  pos δ := (B.group (D.choice x s).pos.key).scaleOrbits (D.ratio x s) (C.O.pos δ)
  neg δ := (B.group (D.choice x s).neg.key).scaleOrbits 1 (C.O.neg δ)

theorem rowTarget (t : (D.E x s).Tests) (δ : C.O.Regular) :
    C.O.target δ (pair (D := D) (x := x) (s := s) (D.splitChart x s t)) =
      C.rowOrbits.target δ (pair (D := D.row) (x := x) (s := s) t) := by
  change _ = C.rowOrbits.target δ (pair (D := D) (x := x) (s := s) t)
  unfold LocalGroup.OrderedOrbits.target pair
  rw [Distribution.tensor_apply_tensor, Distribution.tensor_apply_tensor]
  let p := (D.choice x s).pos
  let n := (D.choice x s).neg
  have hp : left (D := D) (x := x) (s := s) (D.splitChart x s t) =
      D.ratio x s • left (D := D) (x := x) (s := s) t := by
    exact congrArg Subtype.val (p.atKey_scale rfl (D.ratio x s) t.1)
  rw [hp, map_smul]
  change _ = (B.group p.key).orbital
    ((B.group p.key).scaleOrbits (D.ratio x s) (C.O.pos δ)) _ *
    (B.group n.key).orbital ((B.group n.key).scaleOrbits 1 (C.O.neg δ)) _
  rw [LocalGroup.orbital_scaleOrbits, LocalGroup.orbital_scaleOrbits, one_smul]
  rfl

def rowChart : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D.row x s where
  O := C.rowOrbits
  realizes := by
    intro f hf t
    refine (D.splitChart_matches x s f t).symm.trans ((C.realizes f hf _).trans ?_)
    exact forall_congr' fun δ => iff_of_eq (congrArg
      ((B.group x).orbital (C.O.source δ) f = ·) (C.rowTarget t δ))
  ambient := C.ambient
  point := C.point
  source := C.source
  pos := C.pos.onRow (D.ratio x s)
  neg := C.neg.onRow 1

private theorem pos_ne : D.ratio x s * B.correction (B.P (D.choice x s).pos.key).group ≠ 0 :=
  mul_ne_zero (div_ne_zero (corr_nonzero _) (mul_ne_zero (corr_nonzero _) (corr_nonzero _)))
    (corr_nonzero _)

private theorem neg_ne : (1 : ℂ) * B.correction (B.P (D.choice x s).neg.key).group ≠ 0 :=
  mul_ne_zero one_ne_zero (corr_nonzero _)

theorem row_products (y : C.ambient.stable.Q) : y ∈ C.rowChart.products ↔ y ∈ C.products := by
  let l := D.ratio x s * B.correction (B.P (D.choice x s).pos.key).group
  let r := (1 : ℂ) * B.correction (B.P (D.choice x s).neg.key).group
  have hl : l ≠ 0 := pos_ne
  have hr : r ≠ 0 := neg_ne
  constructor
  · rintro ⟨p,hp,n,hn,h⟩
    refine ⟨l • p,C.pos.A.projected.smul_mem l hp,r • n,C.neg.A.projected.smul_mem r hn,
      fun δ => ?_⟩
    exact (h δ).trans (congrArg₂ (· * ·)
      (map_smul (C.pos.read δ) l p).symm (map_smul (C.neg.read δ) r n).symm)
  · rintro ⟨p,hp,n,hn,h⟩
    refine ⟨l⁻¹ • p,C.pos.A.projected.smul_mem _ hp,r⁻¹ • n,C.neg.A.projected.smul_mem _ hn,
      fun δ => ?_⟩
    change C.values y δ = (l • C.pos.read δ (l⁻¹ • p)) * (r • C.neg.read δ (r⁻¹ • n))
    rw [map_smul, map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hl, mul_inv_cancel₀ hr,
      one_smul, one_smul]
    exact h δ

theorem row_classes (y : C.ambient.stable.Q) :
    y ∈ C.rowChart.ProductClasses ↔ y ∈ C.ProductClasses :=
  and_congr (C.row_products y) Iff.rfl

/-- Both ordinary products and the diagonal tests for exchange are
preserved with exactly the same ambient map and symmetry. -/
theorem row_productTests : C.rowChart.ProductTests ↔ C.ProductTests := by
  constructor
  · rintro (⟨R,h,m⟩ | ⟨R,τ,h,a,sq,m⟩)
    · exact Or.inl ⟨R,h,fun f g => (C.row_classes _).mp (m f g)⟩
    · exact Or.inr ⟨R,τ,h,a,sq,fun f => (C.row_classes _).mp (m f)⟩
  · rintro (⟨R,h,m⟩ | ⟨R,τ,h,a,sq,m⟩)
    · exact Or.inl ⟨R,h,fun f g => (C.row_classes _).mpr (m f g)⟩
    · exact Or.inr ⟨R,τ,h,a,sq,fun f => (C.row_classes _).mpr (m f)⟩

end Transfers.ReferenceChart
end PacketTable

namespace LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W]
    {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {G : Index (Quadratic W)}

theorem OverlapProducts.row (h : L.OverlapProducts.{u,v,w,i,g,r,o,a,b,c,d} G) :
    L.row.OverlapProducts.{u,v,w,i,g,r,o,a,b,c,d} G := by
  intro x le co ht s
  obtain ⟨C,hC⟩ := h x le co ht s
  exact ⟨C.rowChart,C.row_productTests.mpr hC⟩

end LocalSystem
end Langlands.Endoscopy.Classification

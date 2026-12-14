import Langlands.BaseChange.Unitary.UnramifiedSimilitude

/-! # Similitudes in a product of local models with common multiplier -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Topology Langlands.BaseChange.Unitary

namespace Langlands.Shimura.KottwitzLocal

universe u v
variable {k A I : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
  {S : I → Type*} [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)]

/-- Ring coordinates respecting the adjoints and the specified multiplier inclusion. -/
structure SimilitudeProduct (σ : AlgebraInvolution k A)
    (C : ∀ i, SimilitudeModel.{u,v} (S i) n) where
  matrix : A ≃+* ∀ i, (C i).unitary.R
  scalar : k →+* ∀ i, S i
  adjoint (x : A) (i : I) : matrix (σ x) i = (C i).adjoint (matrix x i)
  central (x : k) (i : I) : matrix (algebraMap k A x) i = (C i).scalarMatrix (scalar x i)

namespace SimilitudeProduct

variable {σ : AlgebraInvolution k A} {C : ∀ i, SimilitudeModel.{u,v} (S i) n}
  (P : SimilitudeProduct σ C)

def onUnits : Aˣ ≃* ∀ i, (C i).H :=
  (Units.mapEquiv P.matrix.toMulEquiv).trans MulEquiv.piUnits

def diagonal : kˣ →* ∀ i, (S i)ˣ :=
  MulEquiv.piUnits.toMonoidHom.comp (Units.map P.scalar.toMonoidHom)

theorem mem_iff (a : Aˣ) (s : kˣ) : (a,s) ∈ σ.similitudes ↔
    ∀ i, (P.onUnits a i, P.diagonal s i) ∈ (C i).adjoint.similitudes := by
  rw [σ.mem_similitudes_iff, ← P.matrix.injective.eq_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [(C i).adjoint.mem_similitudes_iff, map_mul, Pi.mul_apply, P.adjoint, P.central]
  rfl

/-- The factor maps on similitude points. -/
def components : σ.similitudes →* ∀ i, (C i).G where
  toFun x i := ⟨(P.onUnits x.val.1 i, P.diagonal x.val.2 i),
    (P.mem_iff x.val.1 x.val.2).mp x.property i⟩
  map_one' := by funext i; exact Subtype.ext (Prod.ext (congrFun (map_one P.onUnits) i)
    (congrFun (map_one P.diagonal) i))
  map_mul' x y := by funext i; exact Subtype.ext (Prod.ext
    (congrFun (map_mul P.onUnits x.val.1 y.val.1) i)
    (congrFun (map_mul P.diagonal x.val.2 y.val.2) i))

variable (J : Subgroup (∀ i, (C i).G))
  (hJ : ∀ x, x ∈ J ↔ ∃ s, ∀ i, P.diagonal s i = (C i).multiplier (x i))

def points (hJ : ∀ x, x ∈ J ↔ ∃ s, ∀ i, P.diagonal s i = (C i).multiplier (x i)) :
    σ.similitudes →* J :=
  P.components.codRestrict J fun x => (hJ _).mpr ⟨x.val.2, fun _ => rfl⟩

theorem points_bijective (hs : Function.Injective P.diagonal) :
    Function.Bijective (P.points J hJ) := by
  constructor
  · intro a b h
    have e : P.components a = P.components b := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext
      (P.onUnits.injective (funext fun i => congrArg (C i).matrixUnit (congrFun e i)))
      (hs (funext fun i => congrArg (C i).multiplier (congrFun e i))))
  · intro x
    obtain ⟨s,hs⟩ := (hJ x.val).mp x.property
    obtain ⟨a,ha⟩ := P.onUnits.surjective (fun i => (C i).matrixUnit (x.val i))
    have h : (a,s) ∈ σ.similitudes := by
      apply (P.mem_iff a s).mpr
      intro i
      rw [ha, hs]
      exact (x.val i).property
    exact ⟨⟨(a,s),h⟩, Subtype.ext (funext fun i => Subtype.ext (Prod.ext (congrFun ha i) (hs i)))⟩

variable [TopologicalSpace A] [TopologicalSpace k]

theorem isEmbedding_points (hm : IsEmbedding P.matrix) (hs : IsEmbedding P.scalar) :
    IsEmbedding (P.points J hJ) := by
  have hu : IsEmbedding P.onUnits :=
    ContinuousMulEquiv.piUnits.toHomeomorph.isEmbedding.comp hm.units_map
  have hd : IsEmbedding P.diagonal :=
    ContinuousMulEquiv.piUnits.toHomeomorph.isEmbedding.comp hs.units_map
  have hc : Continuous (P.points J hJ) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact ((continuous_apply i).comp (hu.continuous.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_apply i).comp (hd.continuous.comp (continuous_snd.comp continuous_subtype_val)))
  let project : J → (∀ i, (C i).H) × (∀ i, (S i)ˣ) := fun x =>
    (fun i => (x.val i).val.1, fun i => (x.val i).val.2)
  have hp : Continuous project := by
    exact (continuous_pi fun i => continuous_fst.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val))).prodMk
      (continuous_pi fun i => continuous_snd.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val)))
  have he : IsEmbedding (project ∘ P.points J hJ) :=
    (hu.prodMap hd).comp IsEmbedding.subtypeVal
  exact he.of_comp hc hp

/-- The similitude group with its recorded multiplier in product coordinates. -/
def equivalence (hm : IsEmbedding P.matrix) (hs : IsEmbedding P.scalar) :
    σ.similitudes ≃ₜ* J := by
  let e := MulEquiv.ofBijective (P.points J hJ)
    (P.points_bijective J hJ (MulEquiv.piUnits.injective.comp hs.units_map.injective))
  have he : IsEmbedding e := P.isEmbedding_points J hJ hm hs
  refine ⟨e, he.continuous, he.continuous_iff.mpr ?_⟩
  change Continuous (fun x => e (e.symm x))
  simp only [MulEquiv.apply_symm_apply]
  exact continuous_id

theorem equivalence_matrixUnit (hm : IsEmbedding P.matrix) (hs : IsEmbedding P.scalar)
    (x : σ.similitudes) (i : I) :
    ((C i).matrixUnit ((P.equivalence J hJ hm hs x).val i)).val = P.matrix x.val.1.val i := rfl

theorem equivalence_multiplier (hm : IsEmbedding P.matrix) (hs : IsEmbedding P.scalar)
    (x : σ.similitudes) (i : I) :
    (C i).multiplier ((P.equivalence J hJ hm hs x).val i) = P.diagonal x.val.2 i := rfl

end SimilitudeProduct
end Langlands.Shimura.KottwitzLocal

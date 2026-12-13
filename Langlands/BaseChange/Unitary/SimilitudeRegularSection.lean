import Langlands.BaseChange.Unitary.SimilitudeTransporterRigidity
import Langlands.BaseChange.Unitary.SimilitudeGeometricCentralizers

/-! # A regular section with unchanged centralizer at a finite place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Field

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}
  {g x : G.affinePoints (CommAlgCat.of F F)}

/-- The very same torus represents the centralizer of the nearby point. -/
theorem IsSimilitudeCentralizerTorus.of_rigidity (ht : IsSimilitudeCentralizerTorus g t)
    (hx : Commute x g) (hr : SimilitudeTransporterRigidity g x x) :
    IsSimilitudeCentralizerTorus x t := by
  refine ⟨ht.1, ht.2.1, fun A => ?_⟩
  let f := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A))
  have he := ht.2.2 A
  rw [twistedCentralizer_id] at he ⊢
  ext c
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · have hm : f x ∈ (GroupScheme.affinePointsTarget T.toGrp t A).range := by
      rw [he, Subgroup.mem_centralizer_singleton_iff]
      exact (hx.map f).eq
    rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hm
    let : CommGroup (GroupScheme.affinePoints T.toGrp A) := Hom.commGroup
    have h := (Commute.all a b).map (GroupScheme.affinePointsTarget T.toGrp t A)
    rw [hb] at h
    exact h.eq
  · intro hc
    rw [he, Subgroup.mem_centralizer_singleton_iff]
    exact (hr A c hc.symm).symm

end Field

section Place

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (v : Langlands.Global.FinitePlace k)
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Ωv" => AlgebraicClosure Fv
local notation "Qv" => CommAlgCat.of k Ωv
local notation "liftv" => geometricPointMap (k := k) (F := Fv) G
local notation "B" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap k Fv)) G
local notation "bc" => affinePointsBaseChangeMulEquiv k Fv

attribute [local instance] finitePlaceClosureNorm
private local instance : TopologicalSpace ((B).affinePoints (CommAlgCat.of Fv Fv)) :=
  (B).affinePointsTopologicalSpace _

/-- The centralizer is constant on a neighbourhood in the torus. Two points
in this section related by a geometric conjugator coincide, and the conjugator
already centralizes the original element. -/
theorem exists_similitudeRegularSectionAt {g : Gv} {elliptic : Bool}
    (hg : IsSimilitudeRegularAt i v elliptic g) :
    ∃ U ∈ 𝓝 g, (∀ x ∈ U, Commute x g → IsSimilitudeRegularAt i v elliptic x ∧
      twistedCentralizer (MonoidHom.id _) x = twistedCentralizer (MonoidHom.id _) g) ∧
      (∀ x ∈ U, Commute x g → ∀ y ∈ U, Commute y g → ∀ c : G.affinePoints Qv,
        liftv x * c = c * liftv y → x = y ∧ liftv g * c = c * liftv g) := by
  obtain ⟨i', T, t, ht, hell⟩ := hg
  let : IsAffine (B).X.left := by
    change IsAffine (Limits.pullback G.X.hom (Spec.algebraMap k Fv))
    infer_instance
  let : LocallyOfFiniteType (B).X.hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  obtain ⟨U, hU, hr⟩ := exists_similitudeTransporterNeighborhood Ωv
    (inducing_algebraMap_finitePlaceClosure v).continuous ht
  let e := bc Fv G
  have he : Continuous e := (isHomeomorph_affinePointsBaseChangeMulEquiv k Fv Fv G).continuous
  refine ⟨e ⁻¹' U, he.continuousAt hU, ?_, ?_⟩
  · intro x hx hxg
    have ht' := ht.of_rigidity (hxg.map e) (hr _ hx (hxg.map e) _ hx (hxg.map e))
    refine ⟨⟨i', T, t, ht', hell⟩, ?_⟩
    have heq := (ht'.2.2 (CommAlgCat.of Fv Fv)).symm.trans (ht.2.2 _)
    have hid : CommAlgCat.ofHom (Algebra.ofId Fv Fv) = 𝟙 (CommAlgCat.of Fv Fv) := by ext
    rw [hid, affinePointMap_id, MonoidHom.id_apply, MonoidHom.id_apply] at heq
    ext z
    rw [twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff, ← e.injective.eq_iff, ← e.injective.eq_iff (a := z * g)]
    simp only [map_mul]
    have hh := SetLike.ext_iff.mp heq (e z)
    rw [twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff] at hh
    exact hh
  · intro x hx hxg y hy hyg c hc
    let d := bc Ωv G
    have hn (a : Gv) := affinePointsBaseChangeMulEquiv_naturality k Fv Fv Ωv G
      (Algebra.ofId Fv Ωv) a
    have hh := hr _ hx (hxg.map e) _ hy (hyg.map e) (CommAlgCat.of Fv Ωv) (d c)
    dsimp only at hh
    rw [hn, hn, hn] at hh
    have hcg : liftv g * c = c * liftv g := by
      apply d.injective
      rw [map_mul, map_mul]
      exact hh (by simpa only [map_mul] using congrArg d hc)
    have hm := commute_of_same_torus ht (hxg.map liftv) (show Commute c (liftv g) from hcg.symm)
    exact ⟨geometricPointMap_injective G (mul_left_cancel (hm.eq.symm.trans hc)), hcg⟩

end Place

end Langlands.BaseChange.Unitary

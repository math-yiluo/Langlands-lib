import Langlands.Stabilization.Geometric.RationalTorusFibre
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Descent of the semisimple representative over the identity class -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {H A : GroupScheme (Spec (CommRingCat.of k))} {e : H ⟶ A}

private theorem closed_injective (he : IsClosedSubgroup e) :
    Function.Injective (rationalPoints.map e) := by
  let : IsClosedImmersion e.hom.hom.left := he
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono e.hom.hom).mp h

local notation "b" => algebraBaseMap k L

/-- Descent of a point of a closed subgroup along a field extension. -/
private theorem reflect_range (he : IsClosedSubgroup e) (x : rationalPoints A)
    (hx : rationalExtend k L A x ∈
      (rationalPoints.map ((GroupScheme.baseChange b).map e)).range) :
    x ∈ (rationalPoints.map e).range := by
  let : IsClosedImmersion e.hom.hom.left := he
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  let q : (Over.map b).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _) := Over.homMk b (by simp)
  have hf := fieldExtension_fpqc k L
  let : Flat b := hf.2.1
  let : Surjective b := hf.1
  let : QuasiCompact b := hf.2.2
  let : EffectiveEpi q.left := by change EffectiveEpi b; infer_instance
  have hm : rationalExtend k L A x ∈
      (SubgroupFunctor.range ((GroupScheme.baseChange b).map e)).carrier (Over.mk (𝟙 _)) := hx
  have hq : baseChangePointsEquiv b A (Over.mk (𝟙 _)) (rationalExtend k L A x) = q ≫ x := by
    rw [rationalExtend_eq_baseChangeBasePoint]
    have h := baseChangePointsEquiv_constantPoint b A x (Over.mk (𝟙 _))
    rw [constantPoint_self] at h
    refine h.trans ?_
    unfold constantPoint
    congr 1
  rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange, hq] at hm
  exact SubgroupFunctor.mem_range_of_comp_mem_range e q hm

end Field

namespace GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  (Z : GlobalCentralTorus G) {S : Finset (Place F)}

/-- The same square of embeddings on arbitrary points of the base changed torus. -/
private theorem map_square (v : Place F) (i : G.Index)
    (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj
      Z.Z.toGrp)) :
    rationalPoints.map ((Z.localTorus v).embed ((G.localization v).index i))
        (rationalPoints.map (Z.identify v).hom z) =
      rationalPoints.map ((G.localization v).component i).iso.hom
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
          (Z.embed i)) z) := by
  simp only [rationalPoints.map_apply, Category.assoc]
  exact congrArg (fun f => z ≫ f.hom.hom) (Z.localizes v i)

/-- The diagonal map commutes with the central embeddings. -/
theorem embedAt_rationalAt (S : Finset (Place F)) (i : G.Index)
    (z : rationalPoints Z.Z.toGrp) :
    Z.embedAt S (G.indices S i) (Z.rationalAt S z) =
      G.rationalAt S i (rationalPoints.map (Z.embed i) z) := by
  funext v
  change _ = rationalPoints.map ((G.localization v.val).component i).iso.hom
    (rationalExtend F (AtPlace F v.val) _ (rationalPoints.map (Z.embed i) z))
  rw [rationalExtend_map]
  exact Z.map_square v.val i _

/-- The torus can be detected at any nonempty set of places. -/
theorem rationalAt_mem_range_iff (hS : S.Nonempty) (i : G.Index)
    (s : (G.component i).points) :
    G.rationalAt S i s ∈ (Z.embedAt S (G.indices S i)).range ↔
      s ∈ (rationalPoints.map (Z.embed i)).range := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨v, hv⟩ := hS
    let w : S := ⟨v, hv⟩
    let z := rationalPoints.map (Z.identify v).inv (t w)
    apply reflect_range (L := AtPlace F v) (Z.closed i)
    refine ⟨z, ?_⟩
    apply (cancel_mono ((G.localization v).component i).iso.hom.hom.hom).mp
    rw [← rationalPoints.map_apply, ← rationalPoints.map_apply, ← Z.map_square]
    have hz : rationalPoints.map (Z.identify v).hom z = t w := by
      simp only [z, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    rw [hz]
    exact congrFun ht w
  · rintro ⟨z, rfl⟩
    exact ⟨Z.rationalAt S z, Z.embedAt_rationalAt S i z⟩

/-- A local tuple lifting a rational point is the diagonal of a rational lift. -/
theorem rationalAt_lift (hS : S.Nonempty) (i : G.Index) (s : (G.component i).points)
    (t : Z.Points S) (ht : Z.embedAt S (G.indices S i) t = G.rationalAt S i s) :
    ∃ z, rationalPoints.map (Z.embed i) z = s ∧ Z.rationalAt S z = t := by
  obtain ⟨z, hz⟩ := (Z.rationalAt_mem_range_iff hS i s).mp ⟨t, ht⟩
  refine ⟨z, hz, ?_⟩
  have he := Z.embedAt_rationalAt S i z
  rw [hz, ← ht] at he
  funext v
  exact closed_injective ((Z.localTorus v.val).closed (G.indices S i v)) (congrFun he v)

end GlobalCentralTorus

/-- The rational lift, its local values and the central stabilizer. -/
theorem rationalTorusFibre : RationalTorusFibreStatement.{u} := by
  intro F _ _ G Z ζ S hS i s c hc
  have h : Z.IsIdentityClass (Z.domain S) c.val ↔
      s ∈ (rationalPoints.map (Z.embed i)).range :=
    (GlobalCentralTorus.isIdentityClass_iff_mem_range hc).trans
      (Z.rationalAt_mem_range_iff hS i s)
  have hinj := closed_injective (Z.closed i)
  refine ⟨h.trans ?_, Z.rationalAt_lift hS i s, ?_⟩
  · exact ⟨fun ⟨z, hz⟩ => ⟨z, hz, fun _ hw => hinj (hw.trans hz.symm)⟩,
      fun hz => hz.exists⟩
  · intro hc'
    obtain ⟨z, hz⟩ := h.mp hc'
    refine (Subgroup.eq_bot_iff_forall _).mpr ?_
    rintro a ⟨g, hg⟩
    have hs : Commute s g := hz ▸ (commute_of_mem_center (Z.central i _ z) g)
    apply hinj
    apply mul_right_cancel (b := s)
    rw [← hg, map_one, one_mul, mul_assoc, hs.eq, inv_mul_cancel_left]

end Langlands.Stabilization.Geometric

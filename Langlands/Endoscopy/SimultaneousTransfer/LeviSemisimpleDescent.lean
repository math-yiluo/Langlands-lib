import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleRestriction
import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorel
import Langlands.GroupScheme.Absolute.TorusCentralizerBorelIntersection
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Reductive.FieldExtensionProof

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LeviCentralizerProof

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace LeviSemisimpleDescent

variable {K : Type u} [Field K] {G B M : GroupScheme (Spec (CommRingCat.of K))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {b : B ⟶ G} {t : T.toGrp ⟶ G} {j : M ⟶ G} {a : G ≅ G} {e : B ≅ B}
  {d : T.toGrp ≅ T.toGrp} {r : M ≅ M}

private theorem intersection (hb : b ≫ a.hom = e.hom ≫ b)
    (hj : r.hom ≫ j = j ≫ a.hom) :
    ∃ s : subgroupIntersection j b ≅ subgroupIntersection j b,
      subgroupIntersectionFst j b ≫ r.hom = s.hom ≫ subgroupIntersectionFst j b := by
  let s : pullback j b ≅ pullback j b := {
    hom := pullback.map _ _ _ _ r.hom e.hom a.hom hj.symm hb
    inv := pullback.map _ _ _ _ r.inv e.inv a.inv (inv_square hj).symm (inv_square hb.symm).symm
    hom_inv_id := by apply pullback.hom_ext <;> simp
    inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact ⟨s, (pullback.lift_fst _ _ _).symm⟩

private theorem restrictPair [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hp : IsBorelPair b t) (hb : b ≫ a.hom = e.hom ≫ b) (ht : t ≫ a.hom = d.hom ≫ t)
    (hj : r.hom ≫ j = j ≫ a.hom) (hc : IsClosedSubgroup j)
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) (hz : (Dynamic.centralizer χ).IsRepresentedBy j)
    (hle : SubgroupFunctor.range χ ≤ SubgroupFunctor.range t) :
    ∃ (u : T.toGrp ⟶ M) (s : subgroupIntersection j b ≅ subgroupIntersection j b),
      IsBorelPair (subgroupIntersectionFst j b) u ∧
      subgroupIntersectionFst j b ≫ r.hom = s.hom ≫ subgroupIntersectionFst j b ∧
      u ≫ r.hom = d.hom ≫ u := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨hB, hT, f, hf⟩ := hp
  have : Mono t.hom.hom := hT.2.1.mono_overHom
  have : Mono j.hom.hom := hc.mono_overHom
  have hc' : (torusCentralizer χ).IsRepresentedBy j := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact hz
  have hb' := isSplitTorus_gm.isBorelSubgroup_centralizerIntersection χ j hc' hc b hB
    (le_trans hle (SubgroupFunctor.range_le_of_factor f hf))
  have htr : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨inferInstance, rfl⟩
  let v := htr.liftOfLE χ hle
  have hv : v ≫ t = χ := htr.liftOfLE_comp _ hle
  have htle : SubgroupFunctor.range t ≤ SubgroupFunctor.range j := by
    rw [hz.2, ← hv]
    exact le_trans (maximalTorusCentralizer K G hG T t hT).ge
      (torusCentralizer_le_dynamicCentralizer t v)
  obtain ⟨u, hu⟩ := SubgroupFunctor.exists_factor_of_range_le htle
  have htu : IsMaximalTorus u := IsMaximalTorus.of_comp hc (by rw [hu]; exact hT)
  obtain ⟨s, hs⟩ := intersection hb hj
  refine ⟨u, s, ⟨hb', htu, pullback.lift u f (hu.trans hf.symm), pullback.lift_fst _ _ _⟩, hs, ?_⟩
  apply Grp.hom_ext
  rw [← cancel_mono j.hom.hom, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
    Category.assoc, hj, ← Category.assoc, hu, ht, Category.assoc, hu]

end LeviSemisimpleDescent

open scoped PointInstances

/-- Ambient strong regularity gives a stable Borel pair in the twisted Levi. -/
theorem leviSemisimpleDescent : LeviSemisimpleDescentStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ _ α β L y h
  obtain ⟨m⟩ := h
  let p := L.chart.j y
  let c := toAlgebraicClosure F
  let A := GroupScheme.baseChange c
  let a := A.mapIso (adjointAt α p)
  let r := A.mapIso (adjointAt β y)
  let j := A.map (L.levi ≫ L.incl)
  have hG := L.reductive.baseChange_toAlgebraicClosure
  obtain ⟨B, T, b, t, hp, e, d, hb, ht⟩ := m.semisimple
  change b ≫ a.hom = e.hom ≫ b at hb
  change t ≫ a.hom = d.hom ≫ t at ht
  obtain ⟨k, hk, x, hx⟩ := adjointPower.exists_inner L.finiteOrder p
  have he (n : ℕ) : A.mapIso (adjointPower α p n) =
      (fun s => s ≪≫ a)^[n] (Iso.refl _) := by
    induction n with
    | zero => exact Iso.ext (A.map_id _)
    | succ n ih =>
      rw [show adjointPower α p (n + 1) = adjointPower α p n ≪≫ adjointAt α p from
        Function.iterate_succ_apply' _ _ _, Functor.mapIso_trans, ih, Function.iterate_succ_apply']
  have hx' : (fun s => s ≪≫ a)^[k] (Iso.refl _) = (A.obj G).innerIso x := (he k).symm.trans hx
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power hG hp hb ht hk hx'
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }
  have : IsCommMonObj (A.obj m.Z).X := ((CommGroupScheme.baseChange c).obj Z).comm
  have hi : (endomorphismFixedSubgroup a.hom).IsRepresentedBy (A.map m.i) := by
    rw [show a.hom = A.map (adjointAt α p).hom from rfl,
      FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange c
  obtain ⟨ψ, hc, hψ, hP⟩ := L.exists_invariantCocharacter
  let χ := ψ ≫ L.levi ≫ L.incl
  have hz : (Dynamic.centralizer (Dynamic.baseChangeCocharacter c χ)).IsRepresentedBy j :=
    Dynamic.isRepresentedBy_centralizer_baseChange c χ (L.leviRepresents ψ hP)
  have hs : ψ ≫ (adjointAt β y).hom = ψ := by
    rw [adjointAt, Iso.trans_hom, ← Category.assoc, hψ, hc.comp_innerIso_hom]
  have hf : χ ≫ (adjointAt α p).hom = χ := by
    unfold χ p
    rw [Category.assoc, ← L.leviSquare y, ← Category.assoc, hs]
  have hle : SubgroupFunctor.range (Dynamic.baseChangeCocharacter c χ) ≤ SubgroupFunctor.range t := by
    apply le_trans _ (D.fixed_le_torus hi)
    apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
    change (_ ≫ A.map χ) ≫ A.map (adjointAt α p).hom = _ ≫ A.map χ
    rw [Category.assoc, ← A.map_comp, hf]
  have hj : r.hom ≫ j = j ≫ a.hom := by
    simpa only [j, a, r, p, Functor.mapIso_hom, Functor.map_comp] using congrArg A.map (L.leviSquare y)
  obtain ⟨u, s, hu, hB, hT⟩ := LeviSemisimpleDescent.restrictPair hG hp hb ht hj
    (L.leviClosed.baseChange c) _ hz hle
  exact ⟨_, T, _, u, hu, s, d, hB, hT⟩

end Langlands.Endoscopy.SimultaneousTransfer

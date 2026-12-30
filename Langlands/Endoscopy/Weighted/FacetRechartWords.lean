import Langlands.Endoscopy.Weighted.FacetRechartAction
import Langlands.Endoscopy.Weighted.FacetRechartLift
import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord

/-! # Common normalizer words and comparison of reflection lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Rechart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Facet.affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BC'" => GroupScheme.baseChange (algebraBaseMap L K')

local instance wordFinite {G : GroupScheme (Spec (CommRingCat.of F))} [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((BC).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable {C : Chart R P} {E : Chart R Q} {W : Words R}

/-- The torus calculation for the common character action includes the central directions. -/
theorem Acts.word (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1))
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K)) (l : List C.p.base.support) :
    Acts C (embed C (l.map m.simpleLift).prod) (wordAction C l) where
  torus h := by
    obtain ⟨t, ht, hv⟩ := PinnedWord.word_conj m hw l h
    refine ⟨t, ?_, fun χ => ?_⟩
    · simpa only [map_mul, map_inv, embed_point] using congrArg (embed C) ht
    · rw [wordAction_apply, hv]
  tangent X := by
    obtain ⟨ξ, hξ, hx⟩ := C.toral X
    obtain ⟨ξ₀, hξ₀, hy⟩ := C.toral (weylPoint (wordAction C l) X)
    obtain ⟨ξ', ht, hv⟩ := PinnedWord.word_toral m hw l ξ
    have ht' : IsToralTangent ξ' (C.L.coordinates (weylPoint (wordAction C l) X)) := by
      intro ψ
      obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
      obtain ⟨χ', rfl⟩ := (wordAction C l).surjective χ
      rw [C.L.coordinates_apply, wordAction_apply, hv, ← hξ, C.L.coordinates_apply]
      change X ((wordAction C l).symm (wordAction C l χ')) = X χ'
      rw [LinearEquiv.symm_apply_apply]
    rw [hx, hy, ← Chart.Placement.move_apply C.g, ← Chart.Placement.move_apply C.g,
      embed_adjoint, ht, IsToralTangent.eq_of_isSplitTorus C.p.isSplitTorus ht' hξ₀]

/-- A choice of the pinning and the simple indices witnessing `FromWords`,
together with the invertibility used for the word action. -/
structure Presentation (C : Chart R P) (W : Words R) where
  b : W.base ≃ C.p.toSplitPinning.base.support
  m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)
  index (j : W.base) : C.L.index (b j).val = j.val
  raw (a : R) : C.raw a = adjoint ((BC).obj C.G) K (((W.word a).map b).map m.simpleLift).prod
    (C.p.toSplitPinning.pinning.rootVector (b (W.start a)))
  unit : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K)

namespace Presentation

theorem exists_of_good {N : ℕ} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hc : C.FromWords W) : Nonempty (Presentation C W) := by
  obtain ⟨b, m, hi, hx⟩ := hc
  refine ⟨⟨b, m, hi, fun a => ?_, weyl_isUnit_of_good A C.L hp hr⟩⟩
  rw [hx, List.map_map]; rfl

variable (f : Presentation C W) (g : Presentation E W)

theorem weight (a : R) : simpleWord C.p.toSplitPinning ((W.word a).map f.b) •
    C.p.toSplitPinning.rootDatum.root (f.b (W.start a)).val = C.L.weight (D.datum.root a) := by
  exact word_weight f.m f.unit _ _ ((f.raw a) ▸ C.nonzero a) ((f.raw a) ▸ C.mem a)

/-- The two lattice actions agree on all characters. -/
theorem action_eq (l : List W.base) : wordAction C (l.map f.b) = wordAction E (l.map g.b) := by
  ext χ
  have hi (j : C.p.toSplitPinning.base.support) :
      C.L.index j.val = E.L.index ((f.b.symm.trans g.b) j).val := by
    rw [Equiv.trans_apply, g.index, ← f.index (f.b.symm j), Equiv.apply_symm_apply]
  have e := simpleWord_transport C.L E.L _ hi (l.map f.b) χ
  have em : (l.map f.b).map (f.b.symm.trans g.b) = l.map g.b := by
    simp only [List.map_map, Function.comp_def, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [em] at e
  exact e

private theorem line {l : List W.base} {a b : R} {ε : ℤˣ}
    (he : adjoint ((BC).obj C.G) K
        (((l.map f.b ++ (W.word a).map f.b).map f.m.simpleLift).prod)
        (C.p.toSplitPinning.pinning.rootVector (f.b (W.start a))) =
      (ε : ℤ) • adjoint ((BC).obj C.G) K (((W.word b).map f.b).map f.m.simpleLift).prod
        (C.p.toSplitPinning.pinning.rootVector (f.b (W.start b)))) :
    adjoint C.G K (embed C ((l.map f.b).map f.m.simpleLift).prod) (C.root a) =
      ((ε : ℤ) : K) • C.root b := by
  rw [List.map_append, List.prod_append, map_mul, Module.End.mul_apply, ← f.raw, ← f.raw,
    ← Int.cast_smul_eq_zsmul K] at he
  rw [Chart.root, Chart.root, ← Chart.Placement.move_apply C.g, ← Chart.Placement.move_apply C.g,
    embed_adjoint, he, map_smul]

theorem paired (l : List W.base) : Paired C E (embed C ((l.map f.b).map f.m.simpleLift).prod)
    (embed E ((l.map g.b).map g.m.simpleLift).prod) (wordAction C (l.map f.b)) where
  left := Acts.word f.m f.unit _
  right := (f.action_eq g l).symm ▸ Acts.word g.m g.unit (l.map g.b)
  roots a := by
    let w := simpleWord C.p.toSplitPinning (l.map f.b)
    let b := C.L.index (w.val.indexEquiv (C.L.index.symm a))
    have eb : wordAction C (l.map f.b) (D.datum.root a) = D.datum.root b := by
      apply C.L.weight.injective
      dsimp only [b]
      rw [wordAction_apply, C.L.root, RootPairing.Equiv.root_indexEquiv_eq_smul,
        ← C.L.root (C.L.index.symm a), Equiv.apply_symm_apply]
      rfl
    have e : simpleWord C.p.toSplitPinning (l.map f.b ++ (W.word a).map f.b) •
        C.p.toSplitPinning.rootDatum.root (f.b (W.start a)).val =
        simpleWord C.p.toSplitPinning ((W.word b).map f.b) •
          C.p.toSplitPinning.rootDatum.root (f.b (W.start b)).val := by
      have happ (u v : List C.p.base.support) : simpleWord C.p.toSplitPinning (u ++ v) =
          simpleWord C.p.toSplitPinning u * simpleWord C.p.toSplitPinning v := by
        simp [simpleWord, List.prod_append]
      rw [happ, mul_smul, f.weight, f.weight, ← wordAction_apply, eb]
    let : Infinite K := infinite_of_isSepClosed K
    let : Infinite K' := infinite_of_isSepClosed K'
    obtain ⟨ε, h₁, h₂⟩ := PinnedWordSign.pinnedWordSign f.m g.m (f.b.symm.trans g.b)
      (exists_ne_zero_one_add_ne_zero K) (exists_ne_zero_one_add_ne_zero K')
      (words_pairing C.L E.L f.b g.b f.index g.index) _ _ _ _ e
    refine ⟨b, eb, _, _, Matches.sign ε, f.line h₁, g.line ?_⟩
    simpa only [List.map_append, List.map_map, Function.comp_def, Equiv.trans_apply,
      Equiv.symm_apply_apply] using h₂

theorem simple (j : W.base) : Paired C E (embed C (f.m.simpleLift (f.b j)))
    (embed E (g.m.simpleLift (g.b j))) (D.datum.reflection j.val) := by
  have eq : wordAction C [f.b j] = D.datum.reflection j.val := by
    ext χ
    change C.L.weight.symm (simpleWord C.p.toSplitPinning [f.b j] • C.L.weight χ) = _
    rw [symm_simpleWord_cons, f.index]
    simp [simpleWord]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, eq]
    using f.paired g [j]

include f g in
/-- The word frame reduces a paired lift to a coroot correction and a simple lift. -/
theorem lift {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R} {i : M.G ⟶ C.G} {j : M'.G ⟶ E.G}
    (hi : C.Restricts M h i) (hj : E.Restricts M' h j) (a : S)
    {c : Kˣ} {c' : K'ˣ} {n : Points K M.G} {n' : Points K' M'.G}
    (hn : M.IsRootLift a c n) (hn' : M'.IsRootLift a c' n') (hc : Matches P Q c.val c'.val) :
    Paired C E (n ≫ i.hom.hom) (n' ≫ j.hom.hom) (D.datum.reflection a) := by
  let b := Set.inclusion h a
  let d := W.start b
  let l := W.word b
  rw [lift_eq f.m (l.map f.b) (f.b d) hi a f.unit (f.raw b) hn,
    lift_eq g.m (l.map g.b) (g.b d) hj a g.unit (g.raw b) hn']
  have hp := f.paired g l
  have hcc : Matches P Q (c⁻¹).val (c'⁻¹).val := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]; exact hc.inv
  have hcor := Paired.coroot (C := C) (E := E) (f.b d).val (g.b d).val
    ((f.index d).trans (g.index d).symm) hcc
  have href := word_reflection (l.map f.b) (f.b d) b (f.weight b)
  rw [f.index] at href
  have res := (hp.mul (hcor.mul (f.simple g d))).mul hp.inv
  rw [one_mul, href, mul_inv_cancel_right] at res
  exact res

end Presentation

variable {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R} {i : M.G ⟶ C.G} {j : M'.G ⟶ E.G}
  {U : Set D.I} {V : Words U} {N : ℕ}
  (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
  (hC : C.NormalizedBy V) (hE : E.NormalizedBy V) (hi : C.Restricts M h i) (hj : E.Restricts M' h j)

include hp hr hC hE hi hj

/-- Work in the two larger charts where the word presentations are given,
then descend the action of the reflection. -/
theorem paired_lift (a : S) {c : Kˣ} {c' : K'ˣ} {n : Points K M.G} {n' : Points K' M'.G}
    (hn : M.IsRootLift a c n) (hn' : M'.IsRootLift a c' n') (hc : Matches P Q c.val c'.val) :
    Paired C E (n ≫ i.hom.hom) (n' ≫ j.hom.hom) (D.datum.reflection a) := by
  obtain ⟨T, h₁, i₁, ht, hi₁⟩ := hC
  obtain ⟨T', h₂, j₁, ht', hj₁⟩ := hE
  obtain ⟨f⟩ := Presentation.exists_of_good hp hr ht
  obtain ⟨g⟩ := Presentation.exists_of_good hp hr ht'
  apply Paired.restrict hi₁ hj₁ (Set.inclusion h a)
  rw [Category.assoc, Category.assoc]
  exact f.lift g (hi₁.trans hi) (hj₁.trans hj) a hn hn' hc

private theorem paired_prod (l : List S) (n : S → Points K M.G) (n' : S → Points K' M'.G)
    (hl : ∀ a ∈ l, ∃ (c : Kˣ) (c' : K'ˣ) (x : B.tameField) (y : B'.tameField),
      M.IsRootLift a c (n a) ∧ M'.IsRootLift a c' (n' a) ∧
      c.val = x.val ∧ c'.val = y.val ∧ SameGradedTerm P.graded Q.graded x y) :
    ∃ w ∈ leviWeyl D S, Paired C E ((l.map n).prod ≫ i.hom.hom) ((l.map n').prod ≫ j.hom.hom) w := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, MonObj.one_comp, MonObj.one_comp]
    exact ⟨1, (leviWeyl D S).one_mem, Paired.one⟩
  | cons a l ih =>
    obtain ⟨c, c', _, _, hn, hn', ex, ey, hxy⟩ := hl a (List.mem_cons_self ..)
    have ha := paired_lift hp hr hC hE hi hj a hn hn' (Matches.of_graded c.ne_zero ex ey hxy)
    obtain ⟨w, hw, hpair⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have hm : D.datum.reflection a ∈ leviWeyl D S := Subgroup.subset_closure ⟨a, a.property, rfl⟩
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, MonObj.mul_comp, MonObj.mul_comp]
    exact ⟨_, (leviWeyl D S).mul_mem hm hw, ha.mul hpair⟩

/-- The image of each pair of coboundaries has a common action with Weyl part in the subgroup. -/
theorem paired_coboundary {g : Points K M.G} {g' : Points K' M'.G} (hg : M.PairedTransporters M' g g')
    {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/L)} (hσ : τ.RealizedBy B σ)
    (hσ' : τ.RealizedBy B' σ') :
    ∃ w ∈ leviWeyl D S, Paired C E ((g ≫ i.hom.hom)⁻¹ * (σ • (g ≫ i.hom.hom)))
      ((g' ≫ j.hom.hom)⁻¹ * (σ' • (g' ≫ j.hom.hom))) w := by
  obtain ⟨z, z', l, n, n', e, e', hl, hz⟩ := hg.2.2 τ σ σ' hσ hσ'
  obtain ⟨w, hw, hpair⟩ := paired_prod hp hr hC hE hi hj l n n' hl
  obtain ⟨b, eb, vb⟩ := hi.exists_lift z
  obtain ⟨b', eb', vb'⟩ := hj.exists_lift z'
  have hb : Paired C E (C.point b) (E.point b') 1 := by
    apply Paired.point
    intro χ
    obtain ⟨x, y, ex, ey, hxy⟩ := hz χ
    rw [← vb, ← vb']
    exact Matches.of_graded (Units.ne_zero _) ex ey hxy
  refine ⟨w, hw, ?_⟩
  rw [← Chart.Restricts.galois_comp, ← Chart.Restricts.galois_comp,
    ← GrpObj.inv_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp, ← MonObj.mul_comp,
    e, e', MonObj.mul_comp, MonObj.mul_comp, eb, eb']
  simpa only [one_mul] using hb.mul hpair

end Langlands.Endoscopy.Weighted.Facet.Rechart

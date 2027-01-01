import Langlands.Endoscopy.Cover.Levi.BaerNaturality
import Langlands.Endoscopy.Cover.Levi.BaerCoordinatesProof
import Langlands.Endoscopy.Cover.Levi.CartesianProof
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport

/-! # Cartesian transport of full tuples and naturality of the Baer comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v r' s' v'

open CoverDatum

namespace BaerNaturality

section Algebra

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : Type v} {R' : Type v'} [Finite R] [Finite R']
  {D : CoverDatum F K S R} {E : CoverDatum F K T R'} {f : S ⟶ T}
  {π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet}

private theorem singleton_fibres (hi : Function.Injective π) :
    D.IsReduction E f π ↔ D.PullsLabels E f π := by
  have hf (a : R) : π.fiber (π a) = {a} := by
    ext b
    rw [π.mem_fiber, hi.eq_iff, Finset.mem_singleton]
  constructor
  · intro h a
    simpa only [hf, Finset.sum_singleton] using h (π a)
  · intro h b
    obtain ⟨a, rfl⟩ := π.surjective b
    rw [hf, Finset.sum_singleton, h a]

private theorem symmetric_iff (hi : Function.Injective π) (a : R) :
    E.Symmetric (π a) ↔ D.Symmetric a := by
  simp only [AdmissibleSet.Symmetric, ← π.act, ← π.neg, hi.eq_iff]

private theorem normSign_eq (hi : Function.Injective π) (a : R) (x : Kˣ) :
    E.normSign (π a) x = D.normSign a x := by
  have hu : E.fieldUnits (π a) = D.fieldUnits a := by
    ext y
    change (∀ s, E.act s (π a) = π a → s (y : K) = y) ↔
      (∀ s, D.act s a = a → s (y : K) = y)
    simp only [← π.act, hi.eq_iff]
  have hn : E.IsNorm (π a) x ↔ D.IsNorm a x := by
    simp only [IsNorm, hu, ← π.act, ← π.neg, hi.eq_iff]
  by_cases hs : D.Symmetric a <;> by_cases hx : D.IsNorm a x <;>
    simp [normSign, symmetric_iff hi, hn, hs, hx]

private theorem value_eq (hl : D.PullsLabels E f π) (a : R) (x : Lie.AffinePoints S.toGrp F) :
    E.value (π a) (baerPoints f x) = D.value a x := by
  open TransferFactor in
    change pointValues F K T (pointImage f x) (.ofAdd (E.label (π a))) =
      pointValues F K S x (.ofAdd (D.label a))
  rw [TransferFactor.pointValues_pointImage, hl a]

/-- Transport the point by `f` and reindex every coordinate by the inverse bijection. -/
private def carry (hi : Function.Injective π) (hl : D.PullsLabels E f π) :
    D.fullLifts →* E.fullLifts where
  toFun p := by
    let e := Equiv.ofBijective π ⟨hi, π.surjective⟩
    let y := fun b => p.val.2 (e.symm b)
    have hy (a : R) : y (π a) = p.val.2 a := congrArg p.val.2 (e.symm_apply_apply a)
    refine ⟨(baerPoints f p.val.1, y), ?_, ?_, ?_⟩
    · intro s b
      obtain ⟨a, rfl⟩ := π.surjective b
      change y (E.act s (π a)) = Units.map (s : K →* K) (y (π a))
      rw [← π.act, hy, hy, p.property.1]
    · intro b h
      obtain ⟨a, rfl⟩ := π.surjective b
      change y (π a) / y (E.neg (π a)) = E.value (π a) (baerPoints f p.val.1)
      rw [← π.neg, hy, hy, value_eq hl, p.property.2.1 a ((symmetric_iff hi a).mp h)]
    · intro b h
      obtain ⟨a, rfl⟩ := π.surjective b
      change y (π a) = E.value (π a) (baerPoints f p.val.1)
      rw [hy, value_eq hl, p.property.2.2 a (mt (symmetric_iff hi a).mpr h)]
  map_one' := Subtype.ext (Prod.ext (map_one (baerPoints f)) rfl)
  map_mul' p q := Subtype.ext (Prod.ext (map_mul (baerPoints f) p.val.1 q.val.1) rfl)

private theorem carry_apply (hi : Function.Injective π) (hl : D.PullsLabels E f π)
    (p : D.fullLifts) (a : R) : (carry hi hl p).val.2 (π a) = p.val.2 a :=
  congrArg p.val.2 ((Equiv.ofBijective π ⟨hi, π.surjective⟩).symm_apply_apply a)

private theorem orbit_product (hi : Function.Injective π) (p : D.fullLifts) (q : E.fullLifts)
    (hq : ∀ a, q.val.2 (π a) = p.val.2 a)
    (hc : E.ConstantOnOrbits (fun b => E.normSign b (q.val.2 b))) :
    D.orbitProduct D.normSign (D.sampleLift p) = E.orbitProduct E.normSign (E.sampleLift q) := by
  let e := Equiv.ofBijective π ⟨hi, π.surjective⟩
  have hr (a b : R) : D.signedRel.r a b ↔ E.signedRel.r (π a) (π b) := by
    change (∃ s, D.act s a = b ∨ D.act s a = D.neg b) ↔
      (∃ s, E.act s (π a) = π b ∨ E.act s (π a) = E.neg (π b))
    simp only [← π.act, ← π.neg, hi.eq_iff]
  let w : D.Orbit ≃ E.Orbit := Quotient.congr e hr
  unfold orbitProduct
  refine Finset.prod_equiv w (fun O => by simp [orbitFinset]) (fun O _ => ?_)
  -- The two choices of orbit representative need only be related.
  have hO : E.signedRel.r (π O.out) (w O).out := by
    apply Quotient.exact
    exact (congrArg w (Quotient.out_eq O)).trans (Quotient.out_eq (w O)).symm
  change D.normSign O.out (p.val.2 O.out) = E.normSign (w O).out (q.val.2 (w O).out)
  calc
    _ = E.normSign (π O.out) (q.val.2 (π O.out)) := by rw [hq, normSign_eq hi]
    _ = _ := hc _ _ hO

variable [TopologicalSpace F] [TopologicalSpace K]

private theorem continuous_points (f : S ⟶ T) : Continuous (baerPoints f) :=
  GroupScheme.continuous_affinePointsTarget S.toGrp (CommAlgCat.of F F) (CommGroupScheme.groupHom f)

private theorem continuous_carry (hi : Function.Injective π) (hl : D.PullsLabels E f π) :
    Continuous (carry hi hl) := by
  let e := Equiv.ofBijective π ⟨hi, π.surjective⟩
  have hc : Continuous (fun p : D.fullLifts => p.val.2) := continuous_subtype_val.snd
  have hb : Continuous (fun p : D.fullLifts => baerPoints f p.val.1) :=
    (continuous_points f).comp continuous_subtype_val.fst
  have hy : Continuous (fun p : D.fullLifts => fun b => p.val.2 (e.symm b)) :=
    continuous_pi fun b => (continuous_apply (e.symm b)).comp hc
  exact (hb.prodMk hy).subtype_mk _

private theorem cartesian (hD : D.IsDoubleCover) (hE : E.IsDoubleCover)
    (g : D.BaerTransport E f π) : g.Cartesian := by
  let : IsTopologicalGroup D.DoubleCover := hD.2.2.1
  let : IsTopologicalGroup E.DoubleCover := hE.2.2.1
  let t : Lie.AffinePoints S.toGrp F →ₜ* Lie.AffinePoints T.toGrp F :=
    ⟨baerPoints f, continuous_points f⟩
  obtain ⟨w, hw, _⟩ := cartesianLift D.inl D.projection E.inl E.projection
    hD.2.2.2.2.2.1 hE.2.2.2.2.2.1 t g.map (MonoidHom.ext g.sign) (MonoidHom.ext g.base)
  exact ⟨w, fun x => Prod.ext (hw.1 x).1 (hw.1 x).2⟩

private theorem reindex {E : CoverDatum F K S R'}
    {π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet}
    (hE : E.IsDoubleCover) (g : D.BaerTransport E (𝟙 S) π) (hc : g.Cartesian) :
    ∃ w : D.DoubleCover ≃ₜ* E.DoubleCover, ∀ x, w x = g.map x := by
  obtain ⟨w, hw⟩ := hc
  have hid (x : Lie.AffinePoints S.toGrp F) : baerPoints (𝟙 S) x = x := by
    change x ≫ 𝟙 _ = x
    exact Category.comp_id _
  let e : Pullback E.projection (baerPoints (𝟙 S)) ≃ₜ* E.DoubleCover := {
    toFun := fun z => z.val.1
    invFun := fun y => ⟨(y, E.projection y), (hid _).symm⟩
    left_inv := by
      intro z
      have hz : E.projection z.val.1 = baerPoints (𝟙 S) z.val.2 := z.property
      exact Subtype.ext (Prod.ext rfl (hz.trans (hid _)))
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk hE.2.2.2.2.2.1.isOpenQuotientMap.continuous).subtype_mk _ }
  exact ⟨w.trans e, fun x => congrArg Prod.fst (hw x)⟩

end Algebra

variable {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : Type v} {R' : Type v'} [Finite R] [Finite R']
  {D : CoverDatum F K S R} {E : CoverDatum F K T R'} {f : S ⟶ T}
  {π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet}

private theorem descend (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (hi : Function.Injective π) (hl : D.PullsLabels E f π)
    (hD : D.IsDoubleCover) (hE : E.IsDoubleCover) : Nonempty (D.BaerTransport E f π) := by
  have hP := (baerCoordinates hS D).2.1
  have hQ := (baerCoordinates hT E).2.1
  let m := (MonoidHom.id (rootsOfUnity 2 ℂ)).prodMap (carry hi hl)
  have hk : D.present.ker ≤ (E.present.comp m).ker := by
    intro p hp
    have ht := (hD.2.1 (p.1, D.sampleLift p.2)).mp hp
    apply (hE.2.1 (p.1, E.sampleLift (carry hi hl p.2))).mpr
    have hb : p.2.val.1 = 1 := ht.1
    refine ⟨?_, ?_⟩
    · change baerPoints f p.2.val.1 = 1
      rw [hb, map_one]
    · have hc := ((baerCoordinates hT E).2.2 (carry hi hl p.2)).1
      change (p.1 : ℂˣ) * E.orbitProduct E.normSign (E.sampleLift (carry hi hl p.2)) = 1
      rw [← orbit_product hi p.2 _ (carry_apply hi hl p.2) hc]
      exact ht.2
  let g := D.present.liftOfSurjective hP.surjective ⟨E.present.comp m, hk⟩
  have hg (p : D.FullTuple) : g (D.present p) = E.present (m p) :=
    D.present.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hP.surjective)
      ⟨E.present.comp m, hk⟩ p
  have hgc : Continuous g := by
    apply hP.isQuotientMap.continuous_iff.mpr
    rw [show g ∘ D.present = E.present ∘ m from funext hg]
    exact hQ.continuous.comp (continuous_id.prodMap (continuous_carry hi hl))
  refine ⟨⟨⟨g, hgc⟩, ?_, ?_, fun p => ⟨m p, rfl, rfl, carry_apply hi hl p.2, hg p⟩⟩⟩
  · intro a
    change g (D.present (a, 1)) = E.present (a, 1)
    rw [hg]
    exact congrArg E.present (Prod.ext rfl (map_one (carry hi hl)))
  · intro x
    obtain ⟨p, rfl⟩ := hP.surjective x
    change E.projection (g (D.present p)) = _
    rw [hg]
    rfl

private theorem unique (hS : IsTorus S.toGrp) (a b : D.BaerTransport E f π) : a = b := by
  have hm : a.map = b.map := by
    apply DFunLike.ext
    intro x
    obtain ⟨p, rfl⟩ := (baerCoordinates hS D).2.1.surjective x
    obtain ⟨q, hq₁, hq₂, hq₃, hq⟩ := a.tuple p
    obtain ⟨z, hz₁, hz₂, hz₃, hz⟩ := b.tuple p
    rw [hq, hz]
    refine congrArg E.present (Prod.ext (hq₁.trans hz₁.symm)
      (Subtype.ext (Prod.ext (hq₂.trans hz₂.symm) (funext ?_))))
    intro y
    obtain ⟨i, rfl⟩ := π.surjective y
    exact (hq₃ i).trans (hz₃ i).symm
  cases a
  cases b
  cases hm
  rfl

end BaerNaturality

open BaerNaturality

/-- Cartesian lifts along signed bijections respect the comparison of the Baer sum
with the cover attached to the disjoint union. -/
theorem baerNaturality : BaerNaturalityStatement.{u, r, s, v, r', s', v'} := by
  intro F K _ _ _ _ _ _ S T hS hT
  refine ⟨?_, ?_, ?_⟩
  · intro R R' _ _ D E f π hi
    refine ⟨singleton_fibres hi, ?_⟩
    intro hl hD hE
    obtain ⟨g⟩ := descend hS hT hi hl hD hE
    exact ⟨g, cartesian hD hE g, fun g' _ => unique hS g' g⟩
  · intro R R' _ _ D E π hi hl hD hE
    have hp : D.PullsLabels E (𝟙 S) π := by
      intro x
      rw [CategoryTheory.Functor.map_id, Category.id_comp, hl]
    obtain ⟨g⟩ := descend hS hS hi hp hD hE
    exact ⟨g, reindex hE g (cartesian hD hE g)⟩
  · intro I J R I' J' R' _ _ _ _ _ _ A B D A' B' D' e e' hA hB hD hA' hB' hD'
      c c' f i j k a b d hi hj m
    have square (x : A.SumCover B hA hB) : d.map (c.equiv x) = c'.equiv (m x) := by
      have hs : Function.Surjective (A.sumQuotient B hA hB) :=
        QuotientGroup.mk'_surjective (baerSumRelation (A.extension hA) (B.extension hB)
          (A.extension_central hA) (B.extension_central hB))
      obtain ⟨⟨⟨u, v⟩, huv⟩, rfl⟩ := hs x
      obtain ⟨p, rfl⟩ := (baerCoordinates hS A).2.1.surjective u
      obtain ⟨q, rfl⟩ := (baerCoordinates hS B).2.1.surjective v
      change p.2.val.1 = q.2.val.1 at huv
      obtain ⟨z, ⟨zs, zt, _, zl, zr⟩, hz⟩ := c.join p q huv
      obtain ⟨w, ws, wt, wc, hw⟩ := d.tuple z
      obtain ⟨p', ps, pt, pc, hp⟩ := a.tuple p
      obtain ⟨q', qs, qt, qc, hq⟩ := b.tuple q
      have he : p'.2.val.1 = q'.2.val.1 := by rw [pt, qt, huv]
      obtain ⟨w', ⟨ws', wt', _, wl, wr⟩, hw'⟩ := c'.join p' q' he
      -- Both orders of transport and joining give the very same full tuple.
      have hwq : w = w' := by
        refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ (funext ?_)))
        · rw [ws, zs, ws', ps, qs]
        · rw [wt, zt, wt', pt]
        · intro y
          obtain ⟨x, rfl⟩ := k.surjective y
          obtain ⟨x | x, rfl⟩ := e.surjective x
          · rw [wc, zl, hi, wl, pc]
          · rw [wc, zr, hj, wr, qc]
      rw [hz, hw, hwq, ← hw']
      apply congrArg c'.equiv
      -- On this representative baerSumMap reduces to the quotient of the mapped pair.
      exact congrArg (A'.sumQuotient B' hA' hB') (Subtype.ext (Prod.ext hp.symm hq.symm))
    refine ⟨?_, square⟩
    have hm : (⇑m) = c'.equiv.symm ∘ d.map ∘ c.equiv := by
      funext x
      simp only [Function.comp_apply, square, ContinuousMulEquiv.symm_apply_apply]
    rw [hm]
    exact c'.equiv.symm.continuous.comp (d.map.continuous.comp c.equiv.continuous)

end Langlands.Endoscopy.Cover

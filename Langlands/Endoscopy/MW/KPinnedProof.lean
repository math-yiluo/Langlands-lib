import Langlands.Endoscopy.MW.KPinned
import Langlands.Endoscopy.MW.BasedTransportProof

/-! # Identification of the pinned actions on a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW

attribute [local instance] componentAffine componentFiniteType geometricAffine

theorem basedTransport_aut {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (E : G ≅ G) :
    basedTransport p p E = (pinningProjection p (Aut.of E)).val := by
  let h := adjointQuotientExistence k G p.isConnectedReductive
  let q := h.choose_spec.choose
  have hq : IsAdjointQuotient q := h.choose_spec.choose_spec
  let R := pinnedAutomorphismGroup k G h.choose p q hq
  let a := pinningProjection p (Aut.of E)
  let A := p.basedRootDatumAutLift a
  obtain ⟨hact, -, hker, hlift⟩ := R.choose_spec.choose_spec
  have mem : (Aut.of E)⁻¹ * A ∈ R.choose_spec.choose.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show R.choose_spec.choose A = a from hlift a]
    exact inv_mul_cancel _
  rw [hker] at mem
  obtain ⟨x, hx⟩ := mem
  rw [hact] at hx
  have hA : IsFppfInnerEquivalent A.asIso E := IsFppfLocallyInner.of_adjointPoint q
    hq.isFppfQuotient hq.innerAction hq.innerAction_restrict x
    (congrArg (fun f : Aut G => f.asIso) hx)
  apply Eq.symm
  apply inducesBased_iff.mp
  refine ⟨A.asIso, (p.basedRootDatumAutTorusLift a).asIso, hA,
    p.basedRootDatumAutLift_square a, ?_, a.property⟩
  intro χ
  change a.val.weightMap χ = _
  rw [← RootPairing.Equiv.weightEquiv_apply, ← p.basedRootDatumAutTorusLift_character a]
  rfl

namespace KSpace

private abbrev B := GroupScheme.baseChange (barSpec ℝ).hom

private theorem inner_of_conjugate {G H : GroupScheme (Spec (CommRingCat.of ℝ))}
    (E D : LocalGroupIso G H (barSpec ℝ)) (u : barSpec ℝ ⟶ H.X)
    (h : ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ G.X),
      E.toFun a x = MulAut.conj (a ≫ u) (D.toFun a x)) :
    IsFppfInnerEquivalent E.toBaseChangeIso D.toBaseChangeIso := by
  let y := (baseChangeBasePointsEquiv (barSpec ℝ).hom H).symm u
  have he : D.toBaseChangeIso ≪≫ (B.obj H).innerIso y = E.toBaseChangeIso := by
    apply E.toBaseChangeIso_unique
    intro T x
    rw [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, map_mul,
      map_mul, map_inv, LocalGroupIso.baseChangePointsEquiv_constantSection,
      D.toBaseChangeIso_hom_points, h]
    simp only [y, MulEquiv.apply_symm_apply, MulAut.conj_apply]
  rw [← he]
  simpa only [IsFppfInnerEquivalent, Iso.trans_assoc, Iso.symm_symm_eq] using
    (isFppfLocallyInner_innerIso _ y).transport D.toBaseChangeIso.symm

variable (K : KSpace) (i j : K.family.Index)

theorem comparison_galois : InnerGalois (K.comparison i j) := by
  intro σ
  let ψ := K.frame.ψ i j
  change IsFppfInnerEquivalent ψ.toBaseChangeIso
    (Descent.pullIso (galArrow σ).left (Over.w (galArrow σ)) (Over.w (galArrow σ))
      ψ.toBaseChangeIso)
  rw [← LocalGroupIso.toBaseChangeIso_refine]
  apply inner_of_conjugate _ _ ((K.family.component i).project (K.frame.u i j σ))
  intro T a x
  simp only [Component.project, ← Category.assoc]
  exact K.frame.inner i j σ a x

theorem comparison_frame (f : Frame K.family.component) (hf : f ∈ K.family.frames) :
    IsFppfInnerEquivalent (f.ψ i j).toBaseChangeIso (K.comparison i j) := by
  obtain ⟨g, -, hg⟩ := K.family.isClass
  have aux (b : Frame K.family.component) (hb : b ∈ K.family.frames) :
      IsFppfInnerEquivalent (b.ψ i j).toBaseChangeIso (g.ψ i j).toBaseChangeIso := by
    obtain ⟨u, hu, -⟩ := (hg b).mp hb
    apply inner_of_conjugate _ _ ((K.family.component i).project (u i j))
    intro T a x
    simp only [Component.project, ← Category.assoc]
    exact hu i j a x
  exact (aux f hf).trans (aux K.frame K.member).symm

theorem comparison_comp (l : K.family.Index) :
    K.comparison i l = K.comparison j l ≪≫ K.comparison i j := by
  symm
  refine (K.frame.ψ i l).toBaseChangeIso_unique
    ((K.frame.ψ j l).toBaseChangeIso ≪≫ (K.frame.ψ i j).toBaseChangeIso) ?_
  intro T x
  rw [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
    LocalGroupIso.toBaseChangeIso_hom_points, LocalGroupIso.toBaseChangeIso_hom_points]
  exact (K.frame.comp i j l _ _).symm

theorem comparison_self : K.comparison i i = Iso.refl _ := by
  apply Iso.ext
  apply (cancel_mono (K.comparison i i).hom).mp
  rw [Iso.refl_hom, Category.id_comp]
  exact congrArg Iso.hom (K.comparison_comp i i i).symm

theorem comparison_twist :
    B.mapIso (K.θ j) ≪≫ K.comparison i j =
      K.comparison i j ≪≫ B.mapIso (K.θ i) ≪≫
        (B.obj (K.family.component i).G).innerIso (K.shiftPoint i j) := by
  apply Iso.ext
  let G := (K.family.component i).G
  let E := (K.frame.ψ i j).toBaseChangeIso
  let y := (baseChangeBasePointsEquiv (barSpec ℝ).hom G).symm (K.maps.shift i j)
  change B.map (K.θ j).hom ≫ E.hom =
    E.hom ≫ B.map (K.θ i).hom ≫ ((B.obj G).innerIso y).hom
  apply hom_ext_points
  intro T x
  apply (baseChangePointsEquiv (barSpec ℝ).hom G T).injective
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, comp_innerIso_hom,
    map_mul, map_mul, map_inv, LocalGroupIso.baseChangePointsEquiv_constantSection]
  unfold E y G B
  rw [MulEquiv.apply_symm_apply, LocalGroupIso.toBaseChangeIso_hom_points,
    baseChangePointsEquiv_comp, baseChangePointsEquiv_comp,
    LocalGroupIso.toBaseChangeIso_hom_points]
  exact eq_mul_inv_of_mul_eq (K.maps.intertwine i j _ _)

variable (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j))

theorem pinnedComparison_twist :
    (K.pinnedComparison i j p q).comp (pinnedTwist q (K.θ j)).val =
      (pinnedTwist p (K.θ i)).val.comp (K.pinnedComparison i j p q) := by
  let C := GroupScheme.baseChange (toAlgebraicClosure ℝ)
  let A := C.mapIso (K.θ j)
  let D := C.mapIso (K.θ i)
  let E := K.comparison i j
  let y := K.shiftPoint i j
  let P := p.toSplitPinning
  let Q := q.toSplitPinning
  have h : IsFppfInnerEquivalent (D ≪≫ (C.obj (K.family.component i).G).innerIso y) D := by
    simpa only [IsFppfInnerEquivalent, Iso.trans_assoc, Iso.symm_symm_eq] using
      (isFppfLocallyInner_innerIso _ y).transport D.symm
  have ht : IsFppfInnerEquivalent (A ≪≫ E) (E ≪≫ D) := by
    rw [show A ≪≫ E = E ≪≫ D ≪≫ (C.obj (K.family.component i).G).innerIso y from
      K.comparison_twist i j]
    exact h.precomp E
  have h' := (basedTransport_comp Q Q P A E).symm.trans
    ((basedTransport_inner Q P ht).trans (basedTransport_comp Q P P E D))
  rw [basedTransport_aut Q A, basedTransport_aut P D] at h'
  exact h'

end KSpace

private theorem order_iff {k : Type} [Field k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (e : RootPairing.Equiv q.rootDatum p.rootDatum)
    (a : p.basedRootDatumAut) (b : q.basedRootDatumAut)
    (h : e.comp b.val = a.val.comp e) (n : ℕ) : a ^ n = 1 ↔ b ^ n = 1 := by
  have hw (x) : e.weightMap (b.val.weightMap x) = a.val.weightMap (e.weightMap x) :=
    congrArg (fun f : RootPairing.Equiv q.rootDatum p.rootDatum => f.weightMap x) h
  have hn (x) : e.weightMap ((b ^ n).val.weightMap x) = (a ^ n).val.weightMap (e.weightMap x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change e.weightMap (b.val.weightMap ((b ^ n).val.weightMap x)) =
        a.val.weightMap ((a ^ n).val.weightMap (e.weightMap x))
      rw [hw, ih]
  constructor
  · intro ha
    apply Subtype.ext
    apply StarActionIndependence.equiv_ext_of_weightMap
    intro x
    apply e.bijective_weightMap.1
    rw [hn, ha]
    rfl
  · intro hb
    apply Subtype.ext
    apply StarActionIndependence.equiv_ext_of_weightMap
    intro y
    obtain ⟨x, rfl⟩ := e.bijective_weightMap.2 y
    rw [← hn, hb]
    rfl

theorem kPinned_spec : KPinnedStatement := by
  refine ⟨basedTransport_aut, ?_⟩
  intro K i j p q
  have ht := K.pinnedComparison_twist i j p q
  refine ⟨K.comparison_galois i j, K.comparison_twist i j,
    fun f hf => basedTransport_inner _ _ (K.comparison_frame i j f hf), ?_, ?_, ?_,
    basedTransport_star q p _ (K.comparison_galois i j), ht,
    order_iff p.toSplitPinning q.toSplitPinning _ _ _ ht⟩
  · intro l r
    unfold KSpace.pinnedComparison
    rw [K.comparison_comp i j l]
    exact basedTransport_comp _ _ _ _ _
  · unfold KSpace.pinnedComparison
    rw [K.comparison_self]
    exact (basedTransport_induces _ _ _).trivial (IsFppfLocallyInner.refl _)
  · obtain ⟨-, -, -, -, -, hb⟩ := basedTransport_induces q.toSplitPinning p.toSplitPinning
      (K.comparison i j)
    exact hb

end Langlands.Endoscopy.MW

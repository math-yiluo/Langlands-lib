import Langlands.Geometry.Perverse.FourierWeightKernels

/-! # Compactly supported Fourier tests on the fibers of a projection -/

noncomputable section
universe u
open AlgebraicGeometry AlgebraicGeometry.WeilComplex CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local notation "D" => derivedLowerShriek k ℓ

section
variable {X Y V Z T : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [V.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [QuasiCompact (V ↘ Spec (.of k))] [IsSeparated (V ↘ Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))]
    [LocallyOfFiniteType (T ↘ Spec (.of k))] [QuasiCompact (T ↘ Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]

set_option maxHeartbeats 800000 in
omit [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))] in
lemma compactOnFiber (p : Y ⟶ X) (a : V ⟶ Y) (i : Z ⟶ Y) (r : Z ⟶ T) (j : T ⟶ X)
    [p.IsOver (Spec (.of k))] [a.IsOver (Spec (.of k))] [i.IsOver (Spec (.of k))]
    [r.IsOver (Spec (.of k))] [j.IsOver (Spec (.of k))]
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    [IsClosedImmersion i] [IsClosedImmersion j] (c : IsPullback i r p j)
    (G : WeilSheaf k ℓ V) (hG : G.IsLisse) (K : WeilComplex k ℓ Y)
    (h : (((D) (a ≫ p)).obj ((tensorLisse G hG).obj
      ((upperStar a).obj K))).IsMixedOfWeightsAtMost ι w) :
    (((D) (V ↘ Spec (.of k))).obj ((tensorLisse G hG).obj
      ((upperStar a).obj (((D) i).obj ((upperStar i).obj K))))).IsMixedOfWeightsAtMost ι w := by
  let W := pullback a i
  let s : W ⟶ V := pullback.fst a i
  let b : W ⟶ Z := pullback.snd a i
  have d : IsPullback s b a i := IsPullback.of_hasPullback _ _
  let : W.Over (Spec (.of k)) := ⟨s ≫ V ↘ Spec (.of k)⟩
  have : s.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : b.IsOver (Spec (.of k)) := ⟨by
    change b ≫ Z ↘ Spec (.of k) = s ≫ V ↘ Spec (.of k)
    rw [← comp_over i (Spec (.of k)), ← comp_over a (Spec (.of k)), ← Category.assoc, ← d.w, Category.assoc]⟩
  have : IsClosedImmersion s := MorphismProperty.of_isPullback d.flip inferInstance
  have : LocallyOfFiniteType (W ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType (s ≫ V ↘ Spec (.of k)))
  have : QuasiCompact (W ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (s ≫ V ↘ Spec (.of k)))
  have : IsSeparated (W ↘ Spec (.of k)) := inferInstanceAs (IsSeparated (s ≫ V ↘ Spec (.of k)))
  have dc := d.paste_vert c
  have : LocallyOfFiniteType (b ≫ r) := MorphismProperty.of_isPullback dc inferInstance
  have : QuasiCompact (b ≫ r) := MorphismProperty.of_isPullback dc inferInstance
  have : IsSeparated (b ≫ r) := MorphismProperty.of_isPullback dc inferInstance
  let A := (tensorLisse G hG).obj ((upperStar a).obj K)
  obtain ⟨e⟩ := nonempty_iso_derivedLowerShriek_upperStar (k₀ := k) (l := ℓ)
    (a ≫ p) j (b ≫ r) s dc
  have hz := ((h.upperStar j).of_iso (e.app A)).derivedLowerShriek (T ↘ Spec (.of k))
  have hw := hz.of_iso (compactComp (b ≫ r) ((upperStar s).obj A)).some.symm
  have hv := hw.of_iso (compactComp s ((upperStar s).obj A)).some
  obtain ⟨u⟩ := nonempty_iso_tensorLisse_comp_upperStar s G hG
  obtain ⟨v⟩ := nonempty_iso_derivedLowerShriek_tensorLisse s G hG
  obtain ⟨l⟩ := nonempty_iso_derivedLowerShriek_upperStar (k₀ := k) (l := ℓ) i a s b d.flip
  let E : (upperStar s).obj ((upperStar a).obj K) ≅ (upperStar b).obj ((upperStar i).obj K) :=
    ((upperStarCompIso s a).symm ≪≫ upperStarCongrIso d.w ≪≫ upperStarCompIso b i).app K
  let F := tensorLisse ((WeilSheaf.upperStar s).obj G) (hG.upperStar s)
  exact hv.of_iso (((D) (V ↘ Spec (.of k))).mapIso
    (((D) s).mapIso (u.app ((upperStar a).obj K) ≪≫ F.mapIso E) ≪≫
     v.symm.app ((upperStar b).obj ((upperStar i).obj K)) ≪≫
     (tensorLisse G hG).mapIso (l.symm.app ((upperStar i).obj K))))

end

section
variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]

/-- The compact push of the pulled back complex twisted by a pulled back lisse sheaf. -/
def TestBound {U V : Scheme.{u}} [U.Over (Spec (.of k))] [V.Over (Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (p : Y ⟶ X) (a : V ⟶ Y) (b : V ⟶ U)
    [p.IsOver (Spec (.of k))] [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    (G : WeilSheaf k ℓ U) (hG : G.IsLisse) (K : WeilComplex k ℓ Y) : Prop :=
  (((D) (a ≫ p)).obj ((tensorLisse ((WeilSheaf.upperStar b).obj G) (hG.upperStar b)).obj
    ((upperStar a).obj K))).IsMixedOfWeightsAtMost ι w

/-- Specialize the twisting sheaf to the kernel restricted from the plane. -/
def PlaneTest {U V : Scheme.{u}} [U.Over (Spec (.of k))] [V.Over (Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (p : Y ⟶ X) (a : V ⟶ Y) (b : V ⟶ U)
    [p.IsOver (Spec (.of k))] [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))]
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    (u : U ⟶ affinePlane k) [u.IsOver (Spec (.of k))]
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : WeilComplex k ℓ Y) : Prop :=
  TestBound ι w p a b ((WeilSheaf.upperStar u).obj (fourierKernel ψ))
    ((isLisse_fourierKernel ψ).upperStar u) K

/-- A diagram witnessing the test at a given closed frequency. -/
inductive FourierTestData (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (p : Y ⟶ X) (q : Y ⟶ affineLine k)
    [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))] [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : WeilComplex k ℓ Y) (x : affineLine k) : Type (u + 1) where
  | mk
      (T : Scheme.{u})
      (overT : T.Over (Spec (.of k)))
      (finiteT : IsFinite (T ↘ Spec (.of k)))
      (t : T ⟶ affineLine k)
      (over_t : t.IsOver (Spec (.of k)))
      (U : Scheme.{u})
      (overU : U.Over (Spec (.of k)))
      (ftU : LocallyOfFiniteType (U ↘ Spec (.of k)))
      (qcU : QuasiCompact (U ↘ Spec (.of k)))
      (sepU : IsSeparated (U ↘ Spec (.of k)))
      (u : U ⟶ affinePlane k)
      (r : U ⟶ T)
      (over_u : u.IsOver (Spec (.of k)))
      (over_r : r.IsOver (Spec (.of k)))
      (ft_r : LocallyOfFiniteType r)
      (qc_r : QuasiCompact r)
      (sep_r : IsSeparated r)
      (V : Scheme.{u})
      (overV : V.Over (Spec (.of k)))
      (ftV : LocallyOfFiniteType (V ↘ Spec (.of k)))
      (qcV : QuasiCompact (V ↘ Spec (.of k)))
      (sepV : IsSeparated (V ↘ Spec (.of k)))
      (a : V ⟶ Y)
      (b : V ⟶ U)
      (over_a : a.IsOver (Spec (.of k)))
      (over_b : b.IsOver (Spec (.of k)))
      (ft_a : LocallyOfFiniteType a)
      (qc_a : QuasiCompact a)
      (sep_a : IsSeparated a)
      (ft_b : LocallyOfFiniteType b)
      (qc_b : QuasiCompact b)
      (sep_b : IsSeparated b)
      (covers : x ∈ Set.range t)
      (frequency : IsPullback u r (affinePlane.snd k) t)
      (source : IsPullback a b q (u ≫ affinePlane.fst k))
      (bound : PlaneTest ι w p a b u ψ K)

/-- A compactly supported test at each closed frequency. The two cartesian
squares allow the frequency and the product with the source to be represented
by any convenient schemes over the original finite field. -/
def FourierTests (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (p : Y ⟶ X) (q : Y ⟶ affineLine k)
    [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))] [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : WeilComplex k ℓ Y) : Prop :=
  ∀ x : (affineLine k).finitePoints, Nonempty (FourierTestData ι w p q ψ K x.1)

variable (p : Y ⟶ X) (q : Y ⟶ affineLine k) [p.IsOver (Spec (.of k))] [q.IsOver (Spec (.of k))]
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (ψ : AddChar k (PadicAlgCl ℓ)) {K : WeilComplex k ℓ Y}

private lemma compactTensorOnFiber {Z T : Scheme.{u}} [Z.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))]
    [IsFinite (T ↘ Spec (.of k))] (i : Z ⟶ Y) (r : Z ⟶ T) (j : T ⟶ X)
    [i.IsOver (Spec (.of k))] [r.IsOver (Spec (.of k))] [j.IsOver (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion j]
    (c : IsPullback i r p j)
    {U V : Scheme.{u}} [U.Over (Spec (.of k))] [V.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [QuasiCompact (V ↘ Spec (.of k))] [IsSeparated (V ↘ Spec (.of k))]
    (a : V ⟶ Y) (b : V ⟶ U) (f : U ⟶ affineLine k)
    [a.IsOver (Spec (.of k))] [b.IsOver (Spec (.of k))] [f.IsOver (Spec (.of k))]
    [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated a]
    [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (ha : IsPullback a b q f) (G : WeilSheaf k ℓ U) (hG : G.IsLisse)
    (hw : TestBound ι w p a b G hG K) :
    (((D) (U ↘ Spec (.of k))).obj ((tensorLisse G hG).obj
      ((upperStar f).obj (((D) q).obj (((D) i).obj ((upperStar i).obj K)))))).IsMixedOfWeightsAtMost ι w := by
  apply compactPullTensor q f a b ha G hG
  exact compactOnFiber p a i r j c ((WeilSheaf.upperStar b).obj G) (hG.upperStar b) K hw

private lemma boundAtFrequency {Z T : Scheme.{u}} [Z.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))]
    [IsFinite (T ↘ Spec (.of k))] (i : Z ⟶ Y) (r : Z ⟶ T) (j : T ⟶ X)
    [i.IsOver (Spec (.of k))] [r.IsOver (Spec (.of k))] [j.IsOver (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion j]
    (c : IsPullback i r p j)
    (x : affineLine k) (h : Nonempty (FourierTestData ι w p q ψ K x)) :
    ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of k))) (_ : LocallyOfFiniteType (B ↘ Spec (.of k)))
      (_ : QuasiCompact (B ↘ Spec (.of k))) (t : B ⟶ affineLine k) (_ : t.IsOver (Spec (.of k))),
      x ∈ Set.range t ∧ ((upperStar t).obj ((fourierTransform ψ).obj
        (((D) q).obj (((D) i).obj ((upperStar i).obj K))))).IsMixedOfWeightsAtMost ι (w + 1) := by
  let L := ((D) i).obj ((upperStar i).obj K)
  let M := ((D) q).obj L
  obtain ⟨⟨T', _, _, t, _, U, _, _, _, _, u, r', _, _, _, _, _, V, _, _, _, _, a, b,
    _, _, _, _, _, _, _, _, hx, hu, ha, hw⟩⟩ := h
  refine ⟨T', inferInstance, inferInstance, inferInstance, t, inferInstance, hx, ?_⟩
  apply fourierAt ψ t u r' hu M
  exact compactTensorOnFiber p q i r j c a b (u ≫ affinePlane.fst k) ha
    ((WeilSheaf.upperStar u).obj (fourierKernel ψ)) ((isLisse_fourierKernel ψ).upperStar u) hw

set_option maxHeartbeats 1000000 in
private lemma recoverOnFiber {Z T : Scheme.{u}} [Z.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))] [IsSeparated (Z ↘ Spec (.of k))]
    [IsFinite (T ↘ Spec (.of k))] (i : Z ⟶ Y) (r : Z ⟶ T) (j : T ⟶ X)
    [i.IsOver (Spec (.of k))] [r.IsOver (Spec (.of k))] [j.IsOver (Spec (.of k))]
    [IsClosedImmersion i] [IsClosedImmersion j]
    (c : IsPullback i r p j) [IsFinite (i ≫ q)] (hψ : ψ ≠ 1)
    (hm : WeilMixed ι K) (h : FourierTests ι w p q ψ K) :
    ((upperStar i).obj K).IsMixedOfWeightsAtMost ι w := by
  let L := ((D) i).obj ((upperStar i).obj K)
  let M := ((D) q).obj L
  obtain ⟨v, hv⟩ := hm
  have hM : M.IsMixedOfWeightsAtMost ι v := ((hv.upperStar i).derivedLowerShriek i).derivedLowerShriek q
  obtain ⟨e⟩ := nonempty_iso_derivedLowerShriek_comp (k₀ := k) (l := ℓ) i q
  apply reflectFinitePush (i ≫ q)
  refine IsMixedOfWeightsAtMost.of_iso (e.symm.app ((upperStar i).obj K)) ?_
  apply reflectFourier ψ hψ (K := M)
  apply boundOfPieces ⟨_, fourierUpper ψ hM⟩
  exact fun x ↦ boundAtFrequency p q ψ i r j c x.1 (h x)

set_option maxHeartbeats 800000 in
/-- Fourier tests recover the weight bound on a product with the affine line. -/
lemma recoverFourier (hp : IsPullback p q (X ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))) (hψ : ψ ≠ 1)
    (hm : WeilMixed ι K) (h : FourierTests ι w p q ψ K) : K.IsMixedOfWeightsAtMost ι w := by
  apply boundOfPieces hm
  intro y
  let x : X.finitePoints := ⟨p.base y.1, Scheme.Hom.map_mem_finitePoints p y.2⟩
  let T := Spec (X.residueField x.1)
  let j : T ⟶ X := X.fromSpecResidueField x.1
  let : T.Over (Spec (.of k)) := ⟨j ≫ X ↘ Spec (.of k)⟩
  have : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp
    (X.isClosed_singleton_of_mem_finitePoints x.2)
  have : IsFinite (j ≫ X ↘ Spec (.of k)) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsFinite (T ↘ Spec (.of k)) := inferInstanceAs (IsFinite (j ≫ X ↘ Spec (.of k)))
  let Z := pullback p j
  let i : Z ⟶ Y := pullback.fst p j
  let r : Z ⟶ T := pullback.snd p j
  have c : IsPullback i r p j := IsPullback.of_hasPullback p j
  let : Z.Over (Spec (.of k)) := ⟨i ≫ Y ↘ Spec (.of k)⟩
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : r.IsOver (Spec (.of k)) := ⟨by
    change r ≫ j ≫ X ↘ Spec (.of k) = i ≫ Y ↘ Spec (.of k)
    rw [← Category.assoc, ← c.w, Category.assoc, comp_over]⟩
  have : IsClosedImmersion i := MorphismProperty.of_isPullback c.flip inferInstance
  have : LocallyOfFiniteType (Z ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType (i ≫ Y ↘ Spec (.of k)))
  have : QuasiCompact (Z ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (i ≫ Y ↘ Spec (.of k)))
  have : IsSeparated (Z ↘ Spec (.of k)) := inferInstanceAs (IsSeparated (i ≫ Y ↘ Spec (.of k)))
  have : IsFinite (i ≫ q) := MorphismProperty.of_isPullback (c.paste_horiz hp.flip).flip inferInstance
  have hy : y.1 ∈ Set.range (p.fiberι x.1) := by rw [p.range_fiberι]; exact rfl
  exact ⟨Z, inferInstance, inferInstance, inferInstance, i, inferInstance, hy,
    recoverOnFiber p q ψ i r j c hψ hm h⟩

end
end Langlands.Geometry.Perverse.WeightAmplification

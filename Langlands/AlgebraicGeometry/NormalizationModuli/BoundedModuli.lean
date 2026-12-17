import Langlands.AlgebraicGeometry.NormalizationModuli.SmoothParameter
import Langlands.AlgebraicGeometry.NormalizationModuli.BoundedNormalization

/-! # The universal normalization for families with a common denominator -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter

/-- A bounded presentation whose numerator cuts out a flat locally finitely
presented closed subscheme over the parameter. -/
def IsAdmissible {Y Z S : Scheme.{u}} (f : Y ⟶ S) (ξ : Z ⟶ Y) (J : Y.IdealSheafData) : Prop :=
  ∃ I : Y.IdealSheafData, IsBoundedMap ξ J I ∧ Flat (I.subschemeι ≫ f) ∧
    LocallyOfFinitePresentation (I.subschemeι ≫ f)

/-- The common bound required on every test scheme. -/
def AdmitsBound {Y A : Scheme.{u}} (y : Y ⟶ A) (J : Y.IdealSheafData) : Prop :=
  ∀ (S : Scheme.{u}) (a : S ⟶ A) (M : NormalizationFamily y a),
    IsAdmissible (pullback.snd y a) M.ξ (J.comap (pullback.fst y a))

variable {A : Scheme.{u}} {X T P : Over A} {J : X.left.IdealSheafData}

lemma cartesian_iff (M : NormalizationFamily X.hom T.hom) (N : NormalizationFamily X.hom P.hom)
    (g : T ⟶ P) (v : M.Z ⟶ N.Z) :
    M.IsCartesian N g.left v ↔ IsPullback v M.ξ N.ξ (testMap X g) := by
  constructor
  · rintro ⟨-, hf, hp⟩
    refine IsPullback.of_bot hp ?_ (testMap_isPullback X g)
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, testMap_fst]
      exact hf
    · rw [Category.assoc, Category.assoc, testMap_snd, ← Category.assoc M.ξ]
      exact hp.w
  · intro h
    refine ⟨Over.w g, ?_, h.paste_vert (testMap_isPullback X g)⟩
    unfold NormalizationFamily.toFamily
    rw [← Category.assoc, h.w, Category.assoc, testMap_fst]

namespace SmoothParameter

variable (D : SmoothParameter X J) (N : NormalizationFamily X.hom D.base.hom)
    (hN : IsBoundedMap N.ξ (J.comap (pullback.fst X.hom D.base.hom)) D.ideal)

include hN

lemma hasPullback [IsProper X.hom] (g : T ⟶ D.base) :
    ∃ (M : NormalizationFamily X.hom T.hom) (v : M.Z ⟶ N.Z), M.IsCartesian N g.left v := by
  have := D.numerator.2.1
  have := D.numerator.2.2
  have := N.normalization.1
  have := N.normalization.2.2.2.1
  have sq := testMap_isPullback X g
  have top := IsPullback.of_hasPullback N.ξ (testMap X g)
  have hb := hN.baseChange sq top
  have hn := D.numerator.baseChange sq
  have hs : Smooth (pullback.snd N.ξ (testMap X g) ≫ pullback.snd X.hom T.hom) :=
    MorphismProperty.of_isPullback (P := @Smooth) (top.paste_vert sq) inferInstance
  let M : NormalizationFamily X.hom T.hom :=
    ⟨_, _, hb.simultaneous ⟨hn.1.1, hn.2.1⟩⟩
  exact ⟨M, _, (cartesian_iff M N g _).mpr top⟩

lemma uniqueComparison (hJ : IsFiniteRelativeDivisor X.hom J) (h : AdmitsBound X.hom J)
    (T : Over A) (M : NormalizationFamily X.hom T.hom) :
    ∃! p : (T.left ⟶ D.base.left) × (M.Z ⟶ N.Z), M.IsCartesian N p.1 p.2 := by
  obtain ⟨I, hI, hf, hp⟩ := h _ _ M
  have := D.numerator.2.1
  have := D.numerator.2.2
  have := M.normalization.2.2.2.1
  have ht := hJ.baseChange (IsPullback.of_hasPullback X.hom T.hom)
  obtain ⟨g, hg, hu⟩ := D.classifies T I ⟨hI.isNumeratorIdeal, ht.1.2, hf⟩ hp
    (hI.smooth_blowup (pullback.snd X.hom T.hom))
  have hI' (k : T ⟶ D.base) :
      IsBoundedMap M.ξ ((J.comap (pullback.fst X.hom D.base.hom)).comap (testMap X k)) I := by
    rw [← comap_comp, testMap_fst]; exact hI
  obtain ⟨v, hv, hvu⟩ := (hN.existsUnique_pullback_iff (testMap_isPullback X g) (hI' g)).mpr hg.symm
  refine ⟨⟨g.left, v⟩, (cartesian_iff M N g v).mpr hv, ?_⟩
  rintro ⟨t, w⟩ hw
  let k : T ⟶ D.base := Over.homMk t hw.1
  have hw' := (cartesian_iff M N k w).mp hw
  have he := hu k ((hN.baseChange (testMap_isPullback X k) hw').numerator.symm.trans
    (hI' k).numerator)
  rw [he] at hw'
  exact Prod.ext (congrArg (fun k : T ⟶ D.base => k.left) he) (hvu w hw')

theorem universal [IsProper X.hom] (hJ : IsFiniteRelativeDivisor X.hom J)
    (h : AdmitsBound X.hom J) : N.IsUniversal := by
  constructor
  · intro R r
    let g : Over.mk (r ≫ D.base.hom) ⟶ D.base := Over.homMk r rfl
    exact D.hasPullback N hN g
  · intro R c M
    exact D.uniqueComparison N hN hJ h (Over.mk c) M

end SmoothParameter

/-- A common bound on all simultaneous normalizations suffices to construct the fine moduli scheme. -/
theorem moduli_of_bound {Y : Scheme.{u}} [IsLocallyNoetherian A] (y : Y ⟶ A)
    [IsProper y] [Flat y] (J : Y.IdealSheafData) (hJ : IsFiniteRelativeDivisor y J)
    (hJ₂ : IsFiniteRelativeDivisor y (J ^ 2)) (h : AdmitsBound y J) :
    ∃ (B : Scheme.{u}) (p : B ⟶ A) (N : NormalizationFamily y p),
      IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ N.IsUniversal := by
  let X := Over.mk y
  have : IsProper X.hom := inferInstanceAs (IsProper y)
  have : Flat X.hom := inferInstanceAs (Flat y)
  obtain ⟨D⟩ := exists_smoothParameter X J hJ hJ₂
  have := D.lfp
  have := LocallyOfFiniteType.isLocallyNoetherian D.base.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom D.base.hom)
  have := D.numerator.1.finite
  have := D.smooth
  have hb := D.numerator.1.blowup
  let N : NormalizationFamily X.hom D.base.hom :=
    ⟨_, _, hb.simultaneous ⟨D.numerator.1.1, D.numerator.2.1⟩⟩
  exact ⟨_, _, N, D.separated, inferInstance, D.qc, D.universal N hb hJ h⟩


end Langlands.AlgebraicGeometry.NormalizationModuli

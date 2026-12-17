import Langlands.Ngo.Hitchin.PointedStratification
import Langlands.Ngo.Hitchin.CameralNormalizationProof
import Langlands.AlgebraicGeometry.RadicialStratificationProof
import Langlands.Topology.FrontierStratificationProof

/-! # Stratification of the pointed normalization projection -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

section Universal

variable {Y X A S T U : Scheme.{u}} {q : Y ⟶ X} {x : X ⟶ A} {W : GroupScheme X}
    {ρ : SchemeAction W (Over.mk q)} {a : S ⟶ A} {b : T ⟶ A} {c : U ⟶ A}
    {M : RelativeEquivariantNormalization x ρ a} {N : RelativeEquivariantNormalization x ρ b}
    {P : RelativeEquivariantNormalization x ρ c}

private theorem cartesian_id (M : RelativeEquivariantNormalization x ρ a) :
    M.IsCartesian M (𝟙 S) (𝟙 M.family.Z) := by
  refine ⟨⟨Category.id_comp _, Category.id_comp _, IsPullback.id_horiz _⟩, ?_⟩
  intro R w z z' h
  have hz : z = z' := Over.OverMorphism.ext (by simpa using h)
  subst z'
  exact Category.comp_id _

private theorem cartesian_comp {t : S ⟶ T} {r : T ⟶ U}
    {f : M.family.Z ⟶ N.family.Z} {g : N.family.Z ⟶ P.family.Z}
    (h : M.IsCartesian N t f) (k : N.IsCartesian P r g) :
    M.IsCartesian P (t ≫ r) (f ≫ g) := by
  refine ⟨⟨by rw [Category.assoc, k.1.1, h.1.1],
    by rw [Category.assoc, k.1.2.1, h.1.2.1], h.1.2.2.paste_horiz k.1.2.2⟩, ?_⟩
  intro R w z z' hz
  let y : R ⟶ Over.mk (N.family.toFamily ≫ q) := Over.homMk (z.left ≫ f) (by
    change (z.left ≫ f) ≫ N.family.toFamily ≫ q = R.hom
    rw [Category.assoc, ← Category.assoc f, h.1.2.1]
    exact Over.w z)
  rw [← Category.assoc, h.2 R w z y rfl]
  exact k.2 R w y z' ((Category.assoc _ _ _).trans hz)

/-- Uniqueness of the classifying pairs forces the maps of universal bases to be inverse. -/
private theorem universal_iso (hM : M.IsUniversal) (hN : N.IsUniversal) :
    ∃ e : S ≅ T, e.hom ≫ b = a := by
  obtain ⟨⟨t, f⟩, ht, -⟩ := hN.2 S a M
  obtain ⟨⟨r, g⟩, hr, -⟩ := hM.2 T b N
  refine ⟨⟨t, r, ?_, ?_⟩, ht.1.1⟩
  · exact congrArg Prod.fst ((hM.2 S a M).unique (y₁ := (t ≫ r, f ≫ g))
      (y₂ := (𝟙 S, 𝟙 M.family.Z)) (cartesian_comp ht hr) (cartesian_id M))
  · exact congrArg Prod.fst ((hN.2 T b N).unique (y₁ := (r ≫ t, g ≫ f))
      (y₂ := (𝟙 T, 𝟙 N.family.Z)) (cartesian_comp hr ht) (cartesian_id N))

private theorem universal_properties (hM : M.IsUniversal) (hN : N.IsUniversal)
    [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b] (hb : BijectiveOnGeometricPoints b) :
    IsSeparated a ∧ LocallyOfFiniteType a ∧ QuasiCompact a ∧ BijectiveOnGeometricPoints a := by
  obtain ⟨e, he⟩ := universal_iso hM hN
  rw [← he]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro K _ _
  simp only [← Category.assoc]
  exact (hb K).comp (Iso.homToEquiv e).bijective

end Universal

private theorem geometricPoints_pullback {N P Y : Scheme.{u}} {f : N ⟶ P}
    (hf : BijectiveOnGeometricPoints f) (g : Y ⟶ P) :
    BijectiveOnGeometricPoints (pullback.snd f g) := by
  intro K _ _
  constructor
  · intro a b hab
    change a ≫ pullback.snd f g = b ≫ pullback.snd f g at hab
    refine pullback.hom_ext ?_ hab
    apply (hf K).1
    change (a ≫ pullback.fst f g) ≫ f = (b ≫ pullback.fst f g) ≫ f
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
      ← Category.assoc, hab]
  · intro y
    obtain ⟨n, hn⟩ := (hf K).2 (y ≫ g)
    exact ⟨pullback.lift n y hn, pullback.lift_snd _ _ _⟩

private theorem normalization_strata
    {N P : Scheme.{u}} {f : N ⟶ P} [AlgebraicGeometry.IsNoetherian P]
    [LocallyOfFiniteType f] [QuasiCompact f] (hf : BijectiveOnGeometricPoints f) :
    HasNormalizationStrata f := by
  obtain ⟨S⟩ := (radicialStratification N P f hf).2.2.2
  refine ⟨S, ?_, ?_⟩
  · intro i
    let p := pullback.snd f (S.inclusion i)
    have : IsFinite p := S.finite i
    have : Surjective p := S.surjective i
    have : UniversallyInjective p := S.radicial i
    have : IsIntegral (S.piece i) := S.integral i
    have hp : IsHomeomorph p.base := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨p.continuous, p.isClosedMap, p.injective, p.surjective⟩
    have hi : IrreducibleSpace (pullback f (S.inclusion i) : Scheme.{u}) :=
      (hp.homeomorph _).irreducibleSpace_iff.mpr inferInstance
    have hc := isConnected_range (pullback.fst f (S.inclusion i)).continuous
    obtain ⟨n, hn⟩ := hc.nonempty
    exact ⟨hp, hi, n, hc.subset_connectedComponent hn⟩
  · intro hP
    obtain ⟨i, hi, ho, hd⟩ := S.strata.exists_generic
    exact ⟨i, ⟨hi, ho, hd⟩, fun j hj => le_antisymm (hi j) (hj.1 i)⟩

private theorem pointed_noetherian {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {A : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
    {T C : Over X.left} (π : T ⟶ C) [IsFinite π.left] (rs : C.left.Opens)
    (a : Parameter X C A) (x : A ⟶ X) :
    AlgebraicGeometry.IsNoetherian (pointedBase X rs a π x).left := by
  have : AlgebraicGeometry.IsNoetherian A.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
      __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
  let U := regularAt X rs a x
  have : AlgebraicGeometry.IsNoetherian U.toScheme :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian U.ι
      __ := QuasiCompact.compactSpace_of_compactSpace U.ι }
  let p := (pointedBase X rs a π x).hom
  have : IsFinite p := inferInstanceAs
    (IsFinite (pullback.snd (cameralCover X π a).hom (regularMark X rs a x)))
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian p
          __ := QuasiCompact.compactSpace_of_compactSpace p }

private theorem pullback_properties
    {S N P : Scheme.{u}} {p : N ⟶ S} [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (hp : BijectiveOnGeometricPoints p) (u : P ⟶ S) [AlgebraicGeometry.IsNoetherian P] :
    let f := pullback.snd p u
    IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧
      BijectiveOnGeometricPoints f ∧ HasNormalizationStrata f ∧
      ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ P),
        BijectiveOnGeometricPoints (pullback.snd f g) ∧
        HasNormalizationStrata (pullback.snd f g) := by
  have hf := geometricPoints_pullback hp u
  refine ⟨inferInstance, inferInstance, inferInstance, hf, normalization_strata hf, ?_⟩
  intro Y _ g
  have h := geometricPoints_pullback hf g
  exact ⟨h, normalization_strata h⟩

/-- The pointed projection acquires normalization strata over every Noetherian base
by the cameral moduli theorem and the stratification of geometric point bijections. -/
theorem pointedStratification : PointedStratificationStatement.{u} := by
  intro k _ X _ _ hproj A _ _ T C π _ _ _ rs _ W _ _ ρ hπ a x
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro N p M hM
  obtain ⟨_, N', p', M', hM', hsep, hft, hqc, _, _, hbij⟩ :=
    cameralNormalizationRepresentability k X hproj A T C π rs W ρ hπ a
  obtain ⟨hpsep, hpft, hpqc, hpbij⟩ := universal_properties hM hM' hbij
  have := pointed_noetherian X π rs a x
  exact pullback_properties (p := p) hpbij (forgetToRegular X rs a π x)

end Langlands.Ngo.Hitchin

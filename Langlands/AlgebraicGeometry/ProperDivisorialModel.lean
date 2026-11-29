import Langlands.AlgebraicGeometry.DivisorialValuationRestriction
import Langlands.AlgebraicGeometry.RationalMapDivisorExtension
import WeilConjectures.Compactification.Dense
import WeilConjectures.Mathlib.AlgebraicGeometry.Normalization

/-! # Proper models with a height-one valuation centre -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open Algebra

noncomputable section

namespace Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

/-- A proper model of a scheme with a common dense open and a specified
height-one lift of a valuation centre. -/
structure ProperDivisorialModel {Y : Scheme.{u}} [IsIntegral Y]
    (V : ValuationSubring Y.functionField) (a : Spec (CommRingCat.of V) ⟶ Y) where
  Z : Scheme.{u}
  modification : Z ⟶ Y
  isProper_modification : IsProper modification
  commonOpen : Y.Opens
  dense_commonOpen : Dense (commonOpen : Set Y)
  openEmbedding : commonOpen.toScheme ⟶ Z
  isOpenImmersion_openEmbedding : IsOpenImmersion openEmbedding
  isDominant_openEmbedding : IsDominant openEmbedding
  openEmbedding_comp : openEmbedding ≫ modification = commonOpen.ι
  isIntegral : IsIntegral Z
  normal : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)
  center : Spec (CommRingCat.of V) ⟶ Z
  center_comp : center ≫ modification = a
  center_height_one : ringKrullDim (Z.presheaf.stalk (center (IsLocalRing.closedPoint V))) = 1

private theorem exists_residueIndependent {k R : Type u} [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] [Algebra k (ResidueField R)] (n : ℕ)
    (h : (n : Cardinal) ≤ trdeg k (ResidueField R)) :
    ∃ x : Fin n → R, AlgebraicIndependent k (residue R ∘ x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ResidueField R)
  have hle : Cardinal.lift.{u} (Cardinal.mk (Fin n)) ≤ Cardinal.lift.{0} (Cardinal.mk s) := by
    simpa [hs.cardinalMk_eq_trdeg] using h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
  choose x hx using fun i : Fin n ↦ residue_surjective (R := R) (e i : ResidueField R)
  refine ⟨x, ?_⟩
  simpa only [Function.comp_def, hx] using hs.1.comp e e.injective

private theorem independentCoordinates_generic {k R : Type u} [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] {n : ℕ} (x : Fin n → R)
    (hx : let : Algebra k (ResidueField R) := ((residue R).comp (algebraMap k R)).toAlgebra
      AlgebraicIndependent k (residue R ∘ x)) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) (IsLocalRing.closedPoint R) =
      genericPoint (Spec (CommRingCat.of (MvPolynomial (Fin n) k))) := by
  let : Algebra k (ResidueField R) := ((residue R).comp (algebraMap k R)).toAlgebra
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  ext P
  change MvPolynomial.aeval x P ∈ maximalIdeal R ↔ P ∈ (⊥ : Ideal (MvPolynomial (Fin n) k))
  rw [← residue_eq_zero_iff, Ideal.mem_bot]
  have h (P : MvPolynomial (Fin n) k) :
      residue R (MvPolynomial.aeval x P) = MvPolynomial.aeval (residue R ∘ x) P :=
    MvPolynomial.eval₂_comp_left (residue R) (algebraMap k R) x P
  rw [h]
  exact ⟨hx.eq_zero_of_aeval_eq_zero P, fun hP ↦ by simp [hP]⟩

private theorem genericResidueTrdeg_affineSpace_ge {k : Type u} [Field k] (n : ℕ) :
    (n : Cardinal) ≤ Scheme.residueFieldTrdeg
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
      (genericPoint (Spec (CommRingCat.of (MvPolynomial (Fin n) k)))) := by
  rw [genericPoint_eq_bot_of_affine, Scheme.residueFieldTrdeg_Spec]
  let R := MvPolynomial (Fin n) k
  let P : Ideal R := ⊥
  have : P.IsPrime := Ideal.isPrime_bot
  have h : Function.Injective (algebraMap R P.ResidueField) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_algebraMap_residueField]
  have hle := trdeg_le_of_injective (IsScalarTower.toAlgHom k R P.ResidueField) h
  simpa [R, MvPolynomial.trdeg_of_isDomain] using hle

private theorem exists_coordinate_count {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (s : Cardinal.{u})
    (hs : Scheme.residueFieldTrdeg p (genericPoint Y) ≤ s + 1) :
    ∃ n : ℕ, (n : Cardinal) ≤ s ∧ Scheme.residueFieldTrdeg p (genericPoint Y) ≤ n + 1 := by
  let d := (Scheme.residueFieldTrdeg p (genericPoint Y)).toNat
  have hd : (d : Cardinal) = Scheme.residueFieldTrdeg p (genericPoint Y) :=
    Cardinal.cast_toNat_of_lt_aleph0 (residueFieldTrdeg_lt_aleph0 (p := p) (genericPoint Y))
  cases hd' : d with
  | zero =>
    exact ⟨0, zero_le, by rw [← hd, hd', Nat.cast_zero]; exact zero_le⟩
  | succ n =>
    refine ⟨n, Cardinal.add_one_le_add_one_iff.mp ?_, ?_⟩
    · simpa only [← hd, hd', Nat.cast_succ] using hs
    · rw [← hd, hd', Nat.cast_succ]

set_option maxHeartbeats 2000000 in
/-- The relative compactification of a dense open on which the residue
coordinates are defined makes the centre a height-one point. -/
theorem exists_properDivisorialModel {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : ValuationSubring Y.functionField) (b : k →+* V)
    (a : Spec (CommRingCat.of V) ⟶ Y) (ha : a ≫ p = Spec.map (CommRingCat.ofHom b))
    (haη : Spec.map (CommRingCat.ofHom V.subtype) ≫ a = Y.fromSpecFunctionField)
    (h₀ : a (IsLocalRing.closedPoint V) ≠ genericPoint Y)
    (h : let : Algebra k (ResidueField V) := ((residue V).comp b).toAlgebra
      Scheme.residueFieldTrdeg p (genericPoint Y) ≤ trdeg k (ResidueField V) + 1) :
    Nonempty (ProperDivisorialModel V a) := by
  classical
  let : Algebra k V := b.toAlgebra
  let : Algebra k (ResidueField V) := ((residue V).comp b).toAlgebra
  obtain ⟨n, hn₁, hn₂⟩ := exists_coordinate_count p (trdeg k (ResidueField V)) h
  obtain ⟨x, hx⟩ := exists_residueIndependent n hn₁
  let A := MvPolynomial (Fin n) k
  let pA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType pA := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact pA := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated pA := inferInstanceAs (IsSeparated (Spec.map _))
  let c := denseCompactification pA
  have : IsProper c.g := c.isProper
  have : IsOpenImmersion c.i := c.isOpenImmersion
  let aA : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom)
  have haA : aA ≫ pA = Spec.map (CommRingCat.ofHom b) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : k →+* V ↦ Spec.map (CommRingCat.ofHom g))
      (RingHom.ext (MvPolynomial.aeval x).commutes)
  let YP := pullback p c.g
  let pYP : YP ⟶ Spec (CommRingCat.of k) := pullback.fst p c.g ≫ p
  have : IsProper pYP := inferInstanceAs (IsProper (pullback.fst p c.g ≫ p))
  let aYP : Spec (CommRingCat.of V) ⟶ YP :=
    pullback.lift a (aA ≫ c.i) (by rw [ha, Category.assoc, ← c.comm, haA])
  let iV := Spec.map (CommRingCat.ofHom V.subtype)
  have hηA : (iV ≫ aA) ≫ pA = Y.fromSpecFunctionField ≫ p := by
    rw [Category.assoc, haA, ← ha, ← Category.assoc, haη]
  let u := Scheme.PartialMap.ofFromSpecStalk p pA (iV ≫ aA) hηA
  have hU : genericPoint Y ∈ u.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk p pA _ _
  have hu : u.hom ≫ pA = u.domain.ι ≫ p := Scheme.PartialMap.ofFromSpecStalk_comp p pA _ _
  have : Nonempty u.domain.toScheme := ⟨⟨genericPoint Y, hU⟩⟩
  have : IsIntegral u.domain.toScheme := isIntegral_of_isOpenImmersion u.domain.ι
  let F : u.domain.toScheme ⟶ YP :=
    pullback.lift u.domain.ι (u.hom ≫ c.i) (by rw [Category.assoc, ← c.comm, hu])
  have hF : F ≫ pYP = u.domain.ι ≫ p := by
    change F ≫ pullback.fst p c.g ≫ p = _
    rw [← Category.assoc, pullback.lift_fst]
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have : u.domain.toScheme.IsSeparated := ⟨by
    rw [← terminal.comp_from u.domain.ι]
    infer_instance⟩
  have : IsSeparated F := inferInstance
  have : LocallyOfFiniteType (F ≫ pYP) := by rw [hF]; infer_instance
  have : LocallyOfFiniteType F := locallyOfFiniteType_of_comp F pYP
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := ⟨⟩
  have : QuasiCompact u.domain.ι := inferInstance
  have : QuasiCompact (F ≫ pYP) := by rw [hF]; infer_instance
  have : QuasiCompact F := QuasiCompact.of_comp F pYP
  let c₀ := denseCompactification F
  have : IsProper c₀.g := c₀.isProper
  have : IsOpenImmersion c₀.i := c₀.isOpenImmersion
  have : QuasiCompact c₀.i := by
    have : QuasiCompact (c₀.i ≫ c₀.g) := by rw [← c₀.comm]; infer_instance
    exact QuasiCompact.of_comp c₀.i c₀.g
  have : IsFinite c₀.i.fromNormalization := c₀.i.isFinite_fromNormalization (c₀.g ≫ pYP)
  let Z := c₀.i.normalization
  let j := c₀.i.toNormalization
  let g : Z ⟶ YP := c₀.i.fromNormalization ≫ c₀.g
  have hjg : j ≫ g = F := by
    change c₀.i.toNormalization ≫ c₀.i.fromNormalization ≫ c₀.g = F
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc, ← c₀.comm]
  let r : Z ⟶ Y := g ≫ pullback.fst p c.g
  have : IsProper g := inferInstanceAs (IsProper (c₀.i.fromNormalization ≫ c₀.g))
  have : IsProper r := inferInstanceAs (IsProper (g ≫ pullback.fst p c.g))
  have hjr : j ≫ r = u.domain.ι := by
    change j ≫ g ≫ pullback.fst p c.g = _
    rw [← Category.assoc, hjg, pullback.lift_fst]
  have : IsIntegral Z := inferInstanceAs (IsIntegral c₀.i.normalization)
  have hnU (z : u.domain.toScheme) : IsIntegrallyClosed (u.domain.toScheme.presheaf.stalk z) :=
    (hn (u.domain.ι z)).of_equiv (asIso (u.domain.ι.stalkMap z)).commRingCatIsoToRingEquiv
  have hnZ (z : Z) : IsIntegrallyClosed (Z.presheaf.stalk z) :=
    c₀.i.isIntegrallyClosed_stalk_normalization hnU z
  let iη := u.domain.fromSpecStalkOfMem (genericPoint Y) hU
  have hiη : iη ≫ u.domain.ι = Y.fromSpecFunctionField := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  have hiηA : iη ≫ u.hom = iV ≫ aA := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk p pA _ _
  have hη : (iη ≫ j) ≫ g = iV ≫ aYP := by
    rw [Category.assoc, hjg]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hiη, Category.assoc, pullback.lift_fst, haη]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hiηA, Category.assoc,
        Category.assoc, pullback.lift_snd]
  have hvg := P2MW.S_AlgebraicGeometry_Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk.ValuativePartialMap.existence_of_universallyClosed g
  obtain ⟨⟨lift, hlgen, hlg⟩⟩ := (hvg
    { R := V
      K := Y.functionField
      i₁ := iη ≫ j
      i₂ := aYP
      commSq := ⟨hη⟩ }).exists_lift
  have hlr : lift ≫ r = a := by
    change lift ≫ g ≫ pullback.fst p c.g = _
    rw [← Category.assoc, hlg, pullback.lift_fst]
  let z := lift (IsLocalRing.closedPoint V)
  have hzr : r z = a (IsLocalRing.closedPoint V) :=
    congrArg (fun f : Spec (CommRingCat.of V) ⟶ Y ↦ f (IsLocalRing.closedPoint V)) hlr
  have : IsDominant (j ≫ r) := by
    rw [hjr]
    exact Opens.isDominant_ι u.dense_domain
  have : IsDominant r := IsDominant.of_comp j r
  have hzne : z ≠ genericPoint Z := fun hz ↦ h₀ (by rw [← hzr, hz, dominant_map_genericPoint])
  let rA := g ≫ pullback.snd p c.g
  have hrA : rA ≫ c.g = r ≫ p := by
    simp only [rA, r, Category.assoc, pullback.condition]
  have hzA : rA z = c.i (genericPoint (Spec (CommRingCat.of A))) := by
    have hl : lift ≫ rA = aA ≫ c.i := by
      change lift ≫ g ≫ pullback.snd p c.g = _
      rw [← Category.assoc, hlg, pullback.lift_snd]
    have hh := congrArg (fun f : Spec (CommRingCat.of V) ⟶ c.Z ↦ f (IsLocalRing.closedPoint V)) hl
    change rA z = _ at hh
    rw [hh, Scheme.Hom.comp_apply, independentCoordinates_generic x hx]
  have hzTr : (n : Cardinal) ≤ Scheme.residueFieldTrdeg (r ≫ p) z := by
    have hh := residueFieldTrdeg_le_of_fieldHom (r ≫ p) c.g rA hrA z
    rw [hzA, residueFieldTrdeg_eq_of_fieldOpenImmersion pA c.g c.i c.comm.symm] at hh
    exact (genericResidueTrdeg_affineSpace_ge n).trans hh
  have hηTr : Scheme.residueFieldTrdeg (r ≫ p) (genericPoint Z) =
      Scheme.residueFieldTrdeg p (genericPoint Y) := by
    have hju : j ≫ r ≫ p = u.domain.ι ≫ p := by rw [← Category.assoc, hjr]
    have hj := residueFieldTrdeg_eq_of_fieldOpenImmersion (u.domain.ι ≫ p) (r ≫ p) j hju
      (genericPoint u.domain.toScheme)
    have hi := residueFieldTrdeg_eq_of_fieldOpenImmersion (u.domain.ι ≫ p) p u.domain.ι rfl
      (genericPoint u.domain.toScheme)
    rw [genericPoint_eq_of_isOpenImmersion] at hj hi
    exact hj.trans hi.symm
  have hzdim : ringKrullDim (Z.presheaf.stalk z) = 1 :=
    stalkDim_eq_one_of_residueFieldTrdeg (p := r ≫ p) z hzne
      (hηTr.le.trans (hn₂.trans (add_le_add_left hzTr 1)))
  exact ⟨{
    Z := Z
    modification := r
    isProper_modification := inferInstance
    commonOpen := u.domain
    dense_commonOpen := u.dense_domain
    openEmbedding := j
    isOpenImmersion_openEmbedding := inferInstanceAs (IsOpenImmersion c₀.i.toNormalization)
    isDominant_openEmbedding := inferInstanceAs (IsDominant c₀.i.toNormalization)
    openEmbedding_comp := hjr
    isIntegral := inferInstance
    normal := hnZ
    center := lift
    center_comp := hlr
    center_height_one := hzdim }⟩

/-- A choice of normal proper model on which the valuation centre has height one. -/
def properDivisorialModel {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (V : ValuationSubring Y.functionField) (b : k →+* V)
    (a : Spec (CommRingCat.of V) ⟶ Y) (ha : a ≫ p = Spec.map (CommRingCat.ofHom b))
    (haη : Spec.map (CommRingCat.ofHom V.subtype) ≫ a = Y.fromSpecFunctionField)
    (h₀ : a (IsLocalRing.closedPoint V) ≠ genericPoint Y)
    (h : let : Algebra k (ResidueField V) := ((residue V).comp b).toAlgebra
      Scheme.residueFieldTrdeg p (genericPoint Y) ≤ trdeg k (ResidueField V) + 1) :
    ProperDivisorialModel V a :=
  Classical.choice (exists_properDivisorialModel p hn V b a ha haη h₀ h)

end Langlands.AlgebraicGeometry

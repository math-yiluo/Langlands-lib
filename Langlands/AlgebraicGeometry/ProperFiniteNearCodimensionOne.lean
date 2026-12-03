import Langlands.AlgebraicGeometry.GenericPointAvoidance
import Langlands.AlgebraicGeometry.ProperFibreFiniteSpreading
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Affine.ResidueField
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.RingTheory.Ideal.Over.HeightOne
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Finiteness near points of codimension at most one -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

namespace Langlands.AlgebraicGeometry

private theorem finite_primesOver_containing
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    (m : Ideal R) [m.IsMaximal] (P : Ideal B) [P.IsPrime]
    (h : (Ideal.ResidueField.map (P.under R) P (algebraMap R B) rfl).Finite) :
    {q ∈ m.primesOver B | P ≤ q}.Finite := by
  let p := P.under R
  let A := R ⧸ p
  let C := B ⧸ P
  let K := p.ResidueField
  let L := P.ResidueField
  let : Algebra K L := (Ideal.ResidueField.map p P (algebraMap R B) rfl).toAlgebra
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A C L := IsScalarTower.of_algebraMap_eq fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.ResidueField.map p P (algebraMap R B) rfl (algebraMap R K r) =
      algebraMap B L (algebraMap R B r)
    exact Ideal.ResidueField.map_algebraMap ..
  have : FiniteDimensional K L := h
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_quotient_le p).trans (Ring.krullDimLE_iff.mp inferInstance))
  by_cases hm : p ≤ m
  · let m' : Ideal A := m.map (Ideal.Quotient.mk p)
    have hm' : m'.comap (Ideal.Quotient.mk p) = m := Ideal.comap_map_mk hm
    have : m'.IsMaximal := (Ideal.map_eq_top_or_isMaximal_of_surjective
      (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective ‹m.IsMaximal›).resolve_left fun he => by
        change (m.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = m at hm'
        rw [he, Ideal.comap_top] at hm'
        exact Ideal.IsMaximal.ne_top ‹m.IsMaximal› hm'.symm
    have hfin := (Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient
      A C K L m').2.1
    refine (hfin.image (Ideal.comap (Ideal.Quotient.mk P))).subset ?_
    rintro q ⟨⟨hq, hover⟩, hPq⟩
    let q' : Ideal C := q.map (Ideal.Quotient.mk P)
    have hq' : q'.comap (Ideal.Quotient.mk P) = q := Ideal.comap_map_mk hPq
    have : q.IsPrime := hq
    have : q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPq
    refine ⟨q', ⟨inferInstance, ⟨?_⟩⟩, hq'⟩
    apply Ideal.comap_injective_of_surjective _ (Ideal.Quotient.mk_surjective (I := p))
    rw [hm', Ideal.comap_comap]
    change m = q'.comap ((Ideal.Quotient.mk P).comp (algebraMap R B))
    rw [← Ideal.comap_comap, hq']
    exact hover.over
  · apply Set.Finite.subset Set.finite_empty
    rintro q ⟨⟨_, hover⟩, hPq⟩
    exact (hm (hover.over ▸ Ideal.comap_mono hPq)).elim

private theorem finite_primesOver_maximal
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [IsNoetherianRing B]
    (m : Ideal R) [m.IsMaximal]
    (h : ∀ (P : Ideal B) [P.IsPrime], P ∈ minimalPrimes B →
      (Ideal.ResidueField.map (P.under R) P (algebraMap R B) rfl).Finite) :
    (m.primesOver B).Finite := by
  refine ((minimalPrimes.finite_of_isNoetherianRing B).biUnion
    (fun P hP => ?_) : (⋃ P ∈ minimalPrimes B, {q ∈ m.primesOver B | P ≤ q}).Finite).subset ?_
  · have : P.IsPrime := Ideal.IsMinimalPrime.isPrime hP
    exact finite_primesOver_containing m P (h P hP)
  · rintro q hq
    have : q.IsPrime := hq.1
    obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ q)
    exact Set.mem_biUnion hP ⟨hq, hPq⟩

private theorem quasiFiniteAt_closedPoint {A B : CommRingCat.{u}} [IsLocalRing A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] (φ : A ⟶ B)
    [LocallyOfFiniteType (Spec.map φ)]
    (h : ∀ p ∈ genericPoints (Spec B), ((Spec.map φ).residueFieldMap p).hom.Finite)
    (x : Spec B) (hx : Spec.map φ x = IsLocalRing.closedPoint A) :
    (Spec.map φ).QuasiFiniteAt x := by
  let : Algebra A B := φ.hom.toAlgebra
  have : Algebra.FiniteType A B :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let m := IsLocalRing.maximalIdeal A
  have hf := finite_primesOver_maximal (B := B) m (fun P _ hP => by
    let p : Spec B := ⟨P, inferInstance⟩
    have hp : p ∈ genericPoints (Spec B) :=
      GenericPointAvoidance.mem_genericPoints_iff.mpr fun q hqp => by
        apply PrimeSpectrum.ext
        have hle : q.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes q p).mpr hqp
        exact le_antisymm hle (hP.2 ⟨q.isPrime, bot_le⟩ hle)
    change (Ideal.ResidueField.map (Spec.map φ p).asIdeal p.asIdeal φ.hom _).Finite
    rw [← specResidueFieldMap_bridge φ p]
    rw [CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_left_isIso,
      CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
    exact h p hp)
  have hf' : ((Spec.map φ) ⁻¹' {IsLocalRing.closedPoint A}).Finite := by
    refine Set.Finite.of_injOn (f := PrimeSpectrum.asIdeal) ?_
      (fun p _ q _ e => PrimeSpectrum.ext e) hf
    intro p hp
    refine ⟨p.isPrime, ⟨?_⟩⟩
    exact congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp hp).symm
  rw [← hx] at hf'
  have : Finite ((Spec.map φ).fiber (Spec.map φ x)) :=
    ((Spec.map φ).fiberHomeo (Spec.map φ x)).finite_iff.mpr hf'
  have : DiscreteTopology ((Spec.map φ).fiber (Spec.map φ x)) :=
    JacobsonSpace.discreteTopology (Set.toFinite _)
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

private theorem isIso_residueFieldMap_of_isIso_stalkMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)] : IsIso (f.residueFieldMap x) :=
  (IsLocalRing.ResidueField.mapEquiv
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).toCommRingCatIso.isIso_hom

/-- A proper morphism with finite residue field extensions at the generic points of its
source is finite on an affine neighbourhood of a target point whose Noetherian local ring
has Krull dimension at most one. -/
def ProperFiniteNearCodimensionOneStatement : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f],
    (∀ x ∈ genericPoints X, (f.residueFieldMap x).hom.Finite) →
    ∀ (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)] [Ring.KrullDimLE 1 (Y.presheaf.stalk y)],
      ∃ V : Y.Opens, y ∈ V ∧ IsAffineOpen V ∧ IsFinite (f ∣_ V)

/-- Finiteness near a target point with a Noetherian stalk of dimension at most one. -/
theorem exists_isFinite_morphismRestrict_of_finite_generic_residueFieldMap :
    ProperFiniteNearCodimensionOneStatement.{u} := by
  intro X Y f _ h y _ _
  have : IsProper (f ≫ 𝟙 Y) := by simpa
  simpa only [Scheme.Hom.id_preimage] using
    exists_isFinite_morphismRestrict_of_quasiFiniteAt_fibre f (𝟙 Y) y (fun x hx => by
      let A := Y.presheaf.stalk y
      let i := Y.fromSpecStalk y
      let j : pullback f i ⟶ X := pullback.fst f i
      let g : pullback f i ⟶ Spec A := pullback.snd f i
      have : Flat i := flat_fromSpecStalk Y y
      have : Flat j := MorphismProperty.pullback_fst _ _ ‹Flat i›
      have : IsPreimmersion j := inferInstanceAs (IsPreimmersion (pullback.fst f i))
      have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (pullback.snd f i))
      have hji : j ≫ f = g ≫ i := pullback.condition
      have hs (z : (pullback f i : Scheme.{u})) : IsIso (j.stalkMap z) :=
        isIso_stalkMap_of_flat_isPreimmersion j z
      have hi (z : Spec A) : IsIso (i.stalkMap z) :=
        isIso_stalkMap_of_flat_isPreimmersion i z
      have hqf (z : (pullback f i : Scheme.{u})) :
          g.QuasiFiniteAt z ↔ f.QuasiFiniteAt (j z) := by
        have he := congrArg (fun k : pullback f i ⟶ Y => k.QuasiFiniteAt z) hji
        simpa only [Scheme.Hom.QuasiFiniteAt, Scheme.Hom.stalkMap_comp,
          CommRingCat.hom_comp, RingHom.QuasiFinite.respectsIso.cancel_right_isIso,
          RingHom.QuasiFinite.respectsIso.cancel_left_isIso] using iff_of_eq he.symm
      have hfinite (z : (pullback f i : Scheme.{u})) :
          (g.residueFieldMap z).hom.Finite ↔ (f.residueFieldMap (j z)).hom.Finite := by
        have : IsIso (j.residueFieldMap z) := isIso_residueFieldMap_of_isIso_stalkMap j z
        have : IsIso (i.residueFieldMap (g z)) := isIso_residueFieldMap_of_isIso_stalkMap i _
        have he := congrArg (fun k : pullback f i ⟶ Y => (k.residueFieldMap z).hom.Finite) hji
        simpa only [Scheme.residueFieldMap_comp, CommRingCat.hom_comp,
          RingHom.finite_respectsIso.cancel_right_isIso,
          RingHom.finite_respectsIso.cancel_left_isIso] using iff_of_eq he.symm
      obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := i)
        x (IsLocalRing.closedPoint A) ((show f x = y from hx).trans
          (Scheme.fromSpecStalk_closedPoint (x := y)).symm)
      obtain ⟨B, b, _, w, hw⟩ := Scheme.exists_Spec_apply_eq z
      obtain ⟨φ, hφ⟩ := Spec.map_surjective (b ≫ g)
      have : LocallyOfFiniteType (Spec.map φ) := hφ.symm ▸ inferInstance
      have hφgen (p : Spec B) (hp : p ∈ genericPoints (Spec B)) :
          ((Spec.map φ).residueFieldMap p).hom.Finite := by
        have hbg : b p ∈ genericPoints (pullback f i : Scheme.{u}) :=
          GenericPointAvoidance.mem_genericPoints_of_generalizingMap (Flat.generalizingMap b) hp
        have hjg : j (b p) ∈ genericPoints X :=
          GenericPointAvoidance.mem_genericPoints_of_generalizingMap (Flat.generalizingMap j) hbg
        rw [hφ, Scheme.residueFieldMap_comp, CommRingCat.hom_comp,
          RingHom.finite_respectsIso.cancel_right_isIso]
        exact (hfinite (b p)).mpr (h _ hjg)
      have hw' : Spec.map φ w = IsLocalRing.closedPoint A := by
        rw [hφ]
        change g (b w) = _
        rw [show b w = z from hw]
        exact hz'
      have hq := quasiFiniteAt_closedPoint φ hφgen w hw'
      rw [hφ, Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion,
        show b w = z from hw, hqf, show j z = x from hz] at hq
      exact hq)

end Langlands.AlgebraicGeometry

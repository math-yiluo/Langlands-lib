import Langlands.Ngo.CameralLattice
import Langlands.Ngo.Nonstandard.CameralLifts
import Langlands.Ngo.Nonstandard.HaarPointing
import Langlands.Ngo.Nonstandard.PairedCharacteristic
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry

/-! # Absolute characters and compatible measures of corresponding cameral tori -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

open ToralTwist

section Charts

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
  {F : Type u} [Field F] {r : Spec (CommRingCat.of F) ⟶ S}
  {c : Over.mk r ⟶ M.base.bundle} {d : Over.mk r ⟶ N.base.bundle}
  (J : CameralTorus W c)

/-- A cameral lattice chart at the indicated geometric pointing over the parameter. -/
abbrev chartAt (t : M.Pointing (geometricTest r (SeparableClosure F)))
    (ht : t.lift ≫ M.cover = geometricProjection r (SeparableClosure F) ≫ c) :=
  J.LatticeChart (algebraBaseMap F (SeparableClosure F)) t.frame ⟨t.lift, ht⟩

theorem cameral_isAffine : IsAffine J.group.X.left :=
  J.torus.isTorus.isMultiplicativeType.isAffine

variable {J} {t t' : M.Pointing (geometricTest r (SeparableClosure F))}
  {ht : t.lift ≫ M.cover = geometricProjection r (SeparableClosure F) ≫ c}
  {ht' : t'.lift ≫ M.cover = geometricProjection r (SeparableClosure F) ≫ c}

/-- A geometric translation acts on the input characters of the chart. -/
theorem chartAt_change (L : chartAt J t ht) (L' : chartAt J t' ht')
    (q : A.datum.weylGroup ⋊[weylAction a] D) (hq : W.translate t q = t') :
    L'.char = (weylLift a q).weightEquiv.trans L.char := by
  subst t'
  exact LinearEquiv.ext (L.char_change q L')

/-- The actual Galois representation in this chart is given by the pointed monodromy. -/
theorem chartAt_monodromy (L : chartAt J t ht)
    {π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* A.datum.weylGroup ⋊[weylAction a] D}
    (hπ : W.IsPointedMonodromy r t.frame t.lift π) : HasWeylMonodromy (A := A) a L.char π := by
  intro σ
  apply LinearMap.ext
  intro χ
  change L.char.symm (characterLattice.galoisRepresentation F (SeparableClosure F)
    J.group σ (L.char χ)) = _
  rw [L.galois_char (π := π) hπ, LinearEquiv.symm_apply_apply]
  rfl

/-- Two charts over the same geometric frame, with lifts related by the Cartan comparison. -/
structure PairedCharts (g : M.space.bundle ≅ N.space.bundle)
    (J : CameralTorus W c) (K : CameralTorus V d) where
  point : M.Pointing (geometricTest r (SeparableClosure F))
  first : point.lift ≫ M.cover = geometricProjection r (SeparableClosure F) ≫ c
  second : (mapPointing M N g point).lift ≫ N.cover = geometricProjection r (SeparableClosure F) ≫ d
  left : chartAt J point first
  right : chartAt K (mapPointing M N g point) second

/-- A commuting square transports the first lift to the second parameter. Thus two
charts on these lifts determine simultaneous coordinates. -/
def pairedChartsOfLift (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    (sq : g.hom ≫ N.cover = M.cover ≫ h.hom)
    (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom))
    (s : ρ.F.obj (op (geometricTest r (SeparableClosure F))))
    (x : LiftOver c (Over.mk (algebraBaseMap F (SeparableClosure F))))
    (L : J.LatticeChart (algebraBaseMap F (SeparableClosure F)) s x)
    (L' : K.LatticeChart (algebraBaseMap F (SeparableClosure F)) s
      (cameralLiftEquiv M N g h c sq _ x)) : PairedCharts g J K where
  point := ⟨s, x.val⟩
  first := x.property
  second := (cameralLiftEquiv M N g h c sq _ x).property
  left := L
  right := L'

end Charts

/-- At corresponding regular field parameters, simultaneous charts exist and identify
both Galois actions compatibly with the rational map on characters. -/
def CameralCharactersStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] {r : Spec (CommRingCat.of F) ⟶ S} (c : Over.mk r ⟶ M.base.bundle)
    (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom)) : Prop :=
  GoodResidueCharacteristic ψ k → (∀ d, ψ.ActsTogether (a d) (b d)) →
  IsPairedTwistIso ψ M N g h → c.left ⁻¹ᵁ M.regular = ⊤ →
  Nonempty (PairedCharts g J K) ∧ ∀ E : PairedCharts g J K, CompatibleTori ψ E.left.char E.right.char

open MeasureTheory Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel

/-- In positive characteristic a field point forces the same characteristic in the
residue field of the valued field. -/
theorem residueChar_of_fieldPoint {k F : Type u} [Field k] [Field F] [ValuativeRel F]
    (u : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of k)) (hp : (ringChar k).Prime) :
    ringChar 𝓀[F] = ringChar k := by
  have hk : (ringChar k : F) = 0 := by
    rw [← map_natCast (Spec.preimage u).hom, ringChar.Nat.cast_ringChar, map_zero]
  have ho : (ringChar k : 𝒪[F]) = 0 := by
    apply Subtype.ext
    simpa using hk
  have hr : (ringChar k : 𝓀[F]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[F]), ho, map_zero]
  exact (hp.eq_one_or_self_of_dvd _ ((ringChar.spec _ _).mp hr)).resolve_left
    CharP.ringChar_ne_one

/-- Compatibility witnessed by one simultaneous chart, with the comparison of Cartan
spaces fixing which lifts may be used together. -/
def CameralHaar {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    (g : M.space.bundle ≅ N.space.bundle)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : Spec (CommRingCat.of F) ⟶ S} {c : Over.mk r ⟶ M.base.bundle} {d : Over.mk r ⟶ N.base.bundle}
    (J : CameralTorus W c) (K : CameralTorus V d)
    (mu : @pointMeasure F _ _ J.group (cameral_isAffine J))
    (nu : @pointMeasure F _ _ K.group (cameral_isAffine K)) : Prop :=
  letI := cameral_isAffine J
  letI := cameral_isAffine K
  ∃ E : PairedCharts g J K, PairedHaar ψ E.left.char E.right.char mu nu

/-- Each Haar measure has a unique partner. The relation can be checked using any
simultaneous chart and any integral representative with prime-to-residue multiplier. -/
def CameralHaarStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : Spec (CommRingCat.of F) ⟶ S} (c : Over.mk r ⟶ M.base.bundle)
    (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom)) : Prop :=
  letI := cameral_isAffine J
  letI := cameral_isAffine K
  letI : TopologicalSpace (rationalPoints J.group.toGrp) := rationalPointTopology F J.group.X
  letI : TopologicalSpace (rationalPoints K.group.toGrp) := rationalPointTopology F K.group.X
  letI : MeasurableSpace (rationalPoints J.group.toGrp) := borel (rationalPoints J.group.toGrp)
  letI : MeasurableSpace (rationalPoints K.group.toGrp) := borel (rationalPoints K.group.toGrp)
  GoodResidueCharacteristic ψ k → (∀ d, ψ.ActsTogether (a d) (b d)) →
  IsPairedTwistIso ψ M N g h → c.left ⁻¹ᵁ M.regular = ⊤ →
  (∀ mu : pointMeasure J.group, mu.IsHaarMeasure →
    ∃! nu : pointMeasure K.group, CameralHaar ψ g J K mu nu) ∧
  (∀ nu : pointMeasure K.group, nu.IsHaarMeasure →
    ∃! mu : pointMeasure J.group, CameralHaar ψ g J K mu nu) ∧
  ∀ (E : PairedCharts g J K) (mu : pointMeasure J.group) (nu : pointMeasure K.group),
    (CameralHaar ψ g J K mu nu ↔ PairedHaar ψ E.left.char E.right.char mu nu) ∧
    ∀ (n : ℕ) (p : J.group ⟶ K.group), (ringChar 𝓀[F]).Coprime n →
      RepresentsMultiple E.left.char E.right.char ψ.pull n p →
      (CameralHaar ψ g J K mu nu ↔ MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom p)) mu nu)

end Langlands.Ngo.Nonstandard

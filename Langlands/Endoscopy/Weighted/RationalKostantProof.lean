import Langlands.Endoscopy.Weighted.RationalKostant
import Langlands.Endoscopy.Weighted.SeparableKostantProof
import Langlands.Ngo.ChevalleyRestrictionProof

/-! # Descent of the principal-slice representative -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

namespace RationalKostant

section Split

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

/-- Coordinates with invertible root discriminant come from a regular Cartan vector. -/
theorem cartan_of_unit (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) :
    ∃ z : RegularCartan p, z.x = x := by
  obtain ⟨e, he, -⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, rfl⟩ := (e k).surjective x
  refine ⟨⟨ξ, e k ξ, he k ξ, ?_⟩, rfl⟩
  let := Fintype.ofFinite p.rootIndex
  change IsUnit (e k ξ (∏ i, toralLinear k (p.rootDatum.root i))) at hu
  rw [map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hu
  exact fun i => hu i (Finset.mem_univ i)

private theorem cartan_char (hχ : IsCharacteristicMap p χ) {z z' : RegularCartan p}
    (he : z'.x.comp (toralInvariants k p.rootDatum).val =
      z.x.comp (toralInvariants k p.rootDatum).val) :
    Lie.vectorPoints G k z'.vector ≫ χ = Lie.vectorPoints G k z.vector ≫ χ := by
  unfold RegularCartan.vector toralVector
  rw [hχ.toral_eq z'.tangent, hχ.toral_eq z.tangent, toralCover, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun f => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) he

private theorem slice_unique (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    {Y Z : Additive (lieKernel G k)} (hY : InKostantSlice p Y) (hZ : InKostantSlice p Z)
    (he : Lie.vectorPoints G k Y ≫ χ = Lie.vectorPoints G k Z ≫ χ) : Y = Z := by
  obtain ⟨ε, hε, -⟩ := kostantSection k G p hc χ hχ
  exact congrArg Subtype.val ((hε.sliceEquiv k).injective
    (show hε.sliceEquiv k ⟨Y, hY⟩ = hε.sliceEquiv k ⟨Z, hZ⟩ from he))

private theorem same_map (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    {χ' : Lie.vectorScheme G ⟶ toralBase k p.rootDatum} (hχ' : IsCharacteristicMap p χ') :
    χ' = χ := by
  obtain ⟨e, he, rfl⟩ := hχ
  obtain ⟨e', he', rfl⟩ := hχ'
  rw [(chevalleyRestriction k G p hc).unique he' he]

end Split

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {S : Set D.I} {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] {P : GaloisPinningData F (SeparableClosure F) M}
    [IsAffineHom P.torus.toGrp.X.hom]

local notation "K" => SeparableClosure F
local notation "MK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) M
local notation "pin" => GaloisPinningData.toSplitPinning P
local notation "eL" => Lie.kernelBaseChangeLinearEquiv F K M K
local notation "eG" => Lie.affineBaseChangeEquiv F K M K

local instance affineBaseChangeProof : IsAffineHom (MK).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

variable {L : LeviCoordinates P.toSplitPinning D S} {b : RegularParameter π ρ S}
    {X : ToralPoint D (SeparableClosure F)}

omit [LocallyOfFiniteType M.X.hom] in
/-- Use the chart and slice condition at a prescribed regular Cartan vector. -/
theorem Represents.chart_of_coordinates {y : RationalLie.Space M}
    (hy : Represents π ρ P L y X) (z : RegularCartan pin) (hz : z.x = L.coordinates X) :
    ∃ C : KostantChart (Gal(K/F)) (GeometricLie.Points K M) (Additive (lieKernel M K)) z,
      C.group = (eG).symm ∧ C.lie = (eL).symm.toEquiv ∧
      IsKostantValue pin z.vector (C.lie (GeometricLie.extend K M y).val) := by
  obtain ⟨w, hw, -, C, hG, hL, hv, -⟩ := hy
  have hcoord : w.x = z.x := hw.trans hz.symm
  have ht : w.ξ = z.ξ := by
    obtain ⟨e, he, -⟩ := toralTangent K (pin).torus (pin).isSplitTorus
    apply (e K).injective
    rw [(he K w.ξ).unique w.tangent, (he K z.ξ).unique z.tangent, hcoord]
  have heq : w = z := by
    cases w
    cases z
    cases hcoord
    cases ht
    rfl
  subst w
  exact ⟨C, hG, hL, hv⟩

omit [LocallyOfFiniteType M.X.hom] [IsAffineHom P.torus.toGrp.X.hom] in
/-- Each representative of a regular parameter has invertible Levi discriminant. -/
theorem unit_of_orbit (L : LeviCoordinates P.toSplitPinning D S)
    (hX : toralOrbit S X = b.val) :
    IsUnit (L.coordinates X (rootDiscriminant K (pin).rootDatum).val) := by
  obtain ⟨Y, hY, hr⟩ := b.property.1
  have he := DFunLike.congr_fun (L.invariants (hY.trans hX.symm)) (rootDiscriminant K (pin).rootDatum)
  exact he.symm ▸ L.unit_discriminant hr

private theorem cartan_transport (h : Compatible π ρ P L) (σ : Gal(K/F))
    {z z' : RegularCartan pin} (hz : z.x = L.coordinates X)
    (hz' : z'.x = L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) X)) :
    Lie.baseChangeGaloisEquiv F K M σ z.vector = z'.vector := by
  rw [RegularCartan.vector, KostantGalois.toralVector_tangent]
  apply congrArg (toralVector pin)
  obtain ⟨e, he, -⟩ := toralTangent K (pin).torus (pin).isSplitTorus
  apply (e K).injective
  rw [(he K z'.ξ).unique z'.tangent, hz']
  apply toralAlgHom_ext K
  intro χ
  obtain ⟨ψ, rfl⟩ := (P.galoisAction σ).weightEquiv.surjective χ
  obtain ⟨x, rfl⟩ := L.weight.surjective ψ
  rw [he K, h.action, L.coordinates_apply, ← h.action]
  have ht := KostantGalois.tangent_character σ P.torus z.ξ (L.weight x)
  rw [← z.tangent, hz, L.coordinates_apply] at ht
  refine ht.trans ?_
  exact congrArg (fun a => σ (X a)) ((ρ (π.proj σ)).weightEquiv.symm_apply_apply x).symm

/-- Galois translation changes Cartan coordinates by the prescribed action and
preserves their values on the invariant algebra. -/
theorem stable (h : Compatible π ρ P L) (hX : toralOrbit S X = b.val)
    {z : RegularCartan pin} (hz : z.x = L.coordinates X) (σ : Gal(K/F)) :
    ∃ z' : RegularCartan pin, Lie.baseChangeGaloisEquiv F K M σ z.vector = z'.vector ∧
      z'.x.comp (toralInvariants K (pin).rootDatum).val = z.x.comp (toralInvariants K (pin).rootDatum).val ∧
      z'.x = L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) X) := by
  have hY := b.property.2 σ X hX
  obtain ⟨z', hz'⟩ := cartan_of_unit (p := pin) _ (unit_of_orbit L hY)
  refine ⟨z', cartan_transport h σ hz hz', ?_, hz'⟩
  rw [hz', hz]
  exact L.invariants (hX.trans hY.symm)

/-- The base change equivalences define a Kostant chart at this toral point. -/
theorem chart (h : Compatible π ρ P L) (hX : toralOrbit S X = b.val)
    {z : RegularCartan pin} (hz : z.x = L.coordinates X) :
    ∃ C : KostantChart (Gal(K/F)) (GeometricLie.Points K M) (Additive (lieKernel M K)) z,
      C.group = (eG).symm ∧ C.lie = (eL).symm.toEquiv := by
  refine ⟨⟨(eG).symm, (eL).symm.toEquiv, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro g x
    apply (eL).injective
    change eL ((eL).symm (adjoint M K g x)) = eL (adjoint MK K ((eG).symm g) ((eL).symm x))
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · intro σ g hg
    have he := KostantGalois.point_mem σ (M := M) (U := Dynamic.unipotent (pin).positiveGm)
      (g := (eG).symm g) hg
    rw [KostantGalois.positive σ P (h.pinned σ), KostantGalois.point, MulEquiv.apply_symm_apply] at he
    exact he
  · intro σ g hg
    have he := KostantGalois.point_mem σ (M := M)
      (U := Dynamic.unipotent (Dynamic.oppositeCocharacter (pin).positiveGm)) (g := (eG).symm g) hg
    rw [KostantGalois.negative σ P (h.pinned σ), KostantGalois.point, MulEquiv.apply_symm_apply] at he
    exact he
  · intro σ
    obtain ⟨z', he, hi, -⟩ := stable h hX hz σ
    exact ⟨z', he, hi⟩

variable {χ : Lie.vectorScheme ((GroupScheme.baseChange (algebraBaseMap F
    (SeparableClosure F))).obj M) ⟶ toralBase (SeparableClosure F) P.rootDatum}

private theorem descend (h : Compatible π ρ P L) (hc : GoodCharacteristic K P.base)
    (hχ : IsCharacteristicMap pin χ) (hX : toralOrbit S X = b.val)
    {z : RegularCartan pin} (hz : z.x = L.coordinates X)
    {Y : Additive (lieKernel MK K)} (hY : InKostantSlice pin Y)
    (hchar : Lie.vectorPoints MK K z.vector ≫ χ = Lie.vectorPoints MK K Y ≫ χ)
    {g : Lie.AffinePoints MK K} (hg : adjoint MK K g z.vector = Y) :
    ∃ y : RationalLie.Space M, (eL).symm (GeometricLie.extend K M y).val = Y := by
  have hfix : ∀ σ : Gal(K/F), Lie.baseChangeGaloisEquiv F K M σ Y = Y := by
    intro σ
    obtain ⟨z', he, hi, -⟩ := stable h hX hz σ
    apply slice_unique hc hχ (KostantGalois.slice σ P (h.pinned σ) hc hY) hY
    have hs := congrArg (Lie.baseChangeGaloisEquiv F K M σ) hg
    rw [KostantGalois.adjoint_point, he] at hs
    rw [← hs, hχ.adjoint_eq, cartan_char hχ hi, hchar]
  have hfixed : eL Y ∈ MulAction.fixedPoints (Gal(K/F)) (Additive (lieKernel M K)) := by
    intro σ
    exact (eL).symm_apply_eq.mp (hfix σ)
  obtain ⟨y, hy⟩ := (GeometricLie.fixedEquiv K M).surjective ⟨eL Y, hfixed⟩
  refine ⟨y, (eL).symm_apply_eq.mpr ?_⟩
  exact congrArg Subtype.val hy

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType M.X.hom] in
private theorem compare_target (z : RegularCartan pin) :
    eL z.vector = Lie.targetMapLinear P.inclusion K
      (Lie.kernelBaseChangeLinearEquiv F K P.torus.toGrp K (Additive.ofMul z.ξ)) := by
  have he := Lie.kernelBaseChangeLinearEquiv_target F K K P.inclusion (Additive.ofMul z.ξ)
  exact he

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType M.X.hom] in
/-- Convert conjugacy over the base changed group into the two transporter
identities for the original group over the separable closure. -/
theorem transporter {z : RegularCartan pin} {y : RationalLie.Space M}
    {g : Lie.AffinePoints MK K}
    (hg : adjoint MK K g z.vector = (eL).symm (GeometricLie.extend K M y).val) :
    ∃ a : GeometricLie.Points K M,
      adjoint M K a (GeometricLie.extend K M y).val = Lie.targetMapLinear P.inclusion K
        (Lie.kernelBaseChangeLinearEquiv F K P.torus.toGrp K (Additive.ofMul z.ξ)) ∧
      a⁻¹ • eL z.vector = (GeometricLie.extend K M y).val := by
  have ha := congrArg (eL) hg
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.apply_symm_apply] at ha
  have ha' : (eG g : GeometricLie.Points K M) • eL z.vector = (GeometricLie.extend K M y).val := ha
  refine ⟨(eG g)⁻¹, ?_, by rw [inv_inv]; exact ha'⟩
  rw [← compare_target z]
  exact (inv_smul_eq_iff.mpr ha'.symm)

private theorem common_value (h : Compatible π ρ P L) (hc : GoodCharacteristic K P.base)
    (hχ : IsCharacteristicMap pin χ) {y : RationalLie.Space M}
    (hY : InKostantSlice pin ((eL).symm (GeometricLie.extend K M y).val))
    (hX : toralOrbit S X = b.val) {z : RegularCartan pin} (hz : z.x = L.coordinates X)
    (hchar : Lie.vectorPoints MK K z.vector ≫ χ =
      Lie.vectorPoints MK K ((eL).symm (GeometricLie.extend K M y).val) ≫ χ)
    (X' : ToralPoint D K) (hX' : toralOrbit S X' = b.val) : Represents π ρ P L y X' := by
  have hu := unit_of_orbit L hX'
  obtain ⟨z', hz'⟩ := cartan_of_unit (p := pin) _ hu
  rw [← hz'] at hu
  have hi : z'.x.comp (toralInvariants K (pin).rootDatum).val =
      z.x.comp (toralInvariants K (pin).rootDatum).val := by
    rw [hz', hz]
    exact L.invariants (hX.trans hX'.symm)
  have hchar' := (cartan_char hχ hi).trans hchar
  obtain ⟨C, hCG, hCL⟩ := chart h hX' hz'
  refine ⟨z', hz', hu, C, hCG, hCL, ?_⟩
  rw [hCL]
  refine ⟨⟨hY, χ, hχ, hchar'⟩, ?_, ?_⟩
  · intro σ
    obtain ⟨z'', he, -, hx⟩ := stable h hX' hz' σ
    exact ⟨z'', he, hx⟩
  · obtain ⟨Y', ⟨hs, he, g, hg⟩, -⟩ := separableKostant K MK pin hc z'.ξ z'.x z'.tangent hu χ hχ
    have heq := slice_unique hc hχ hs hY (he.symm.trans hchar')
    exact transporter (z := z') (y := y) (hg.trans heq)

private theorem unique_value (hc : GoodCharacteristic K P.base) (hχ : IsCharacteristicMap pin χ)
    {y y' : RationalLie.Space M} {z : RegularCartan pin} (hz : z.x = L.coordinates X)
    (hY : InKostantSlice pin ((eL).symm (GeometricLie.extend K M y).val))
    (hchar : Lie.vectorPoints MK K z.vector ≫ χ =
      Lie.vectorPoints MK K ((eL).symm (GeometricLie.extend K M y).val) ≫ χ)
    (hy' : Represents π ρ P L y' X) : y' = y := by
  obtain ⟨z', hz', -, C, -, hCL, hv, -⟩ := hy'
  rw [hCL] at hv
  obtain ⟨hs, χ', hχ', he⟩ := hv
  rw [same_map hc hχ hχ'] at he
  have hi : z'.x.comp (toralInvariants K (pin).rootDatum).val =
      z.x.comp (toralInvariants K (pin).rootDatum).val := by rw [hz', hz]
  apply (GeometricLie.fixedEquiv K M).injective
  apply Subtype.ext
  apply (eL).symm.injective
  exact slice_unique hc hχ hs hY (he.symm.trans ((cartan_char hχ hi).trans hchar))

private theorem construction (h : Compatible π ρ P L) (hc : GoodCharacteristic K P.base)
    (b : RegularParameter π ρ S) : ∃! y : RationalLie.Space M,
      ∀ X, toralOrbit S X = b.val → Represents π ρ P L y X := by
  obtain ⟨X, hX, hr⟩ := b.property.1
  obtain ⟨z, hz⟩ := cartan_of_unit (p := pin) _ (L.unit_discriminant hr)
  have hu : IsUnit (z.x (rootDiscriminant K (pin).rootDatum).val) := by
    rw [hz]
    exact L.unit_discriminant hr
  obtain ⟨e, he, -⟩ := chevalleyRestriction K MK pin hc
  let χ := characteristicMapOf pin e
  have hχ : IsCharacteristicMap pin χ := ⟨e, he, rfl⟩
  obtain ⟨Y, ⟨hY, hchar, g, hg⟩, -⟩ := separableKostant K MK pin hc z.ξ z.x z.tangent hu χ hχ
  obtain ⟨y, hy⟩ := descend h hc hχ hX hz hY hchar hg
  rw [← hy] at hY hchar
  refine ⟨y, common_value h hc hχ hY hX hz hchar, ?_⟩
  intro y' hy'
  exact unique_value hc hχ hz hY hchar (hy' X hX)

end RationalKostant

/-- Rational Kostant descent over the full separable closure, for the given action
on the character lattice of the Levi. -/
theorem rationalKostant {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    [IsAffineHom P.torus.toGrp.X.hom] (L : LeviCoordinates P.toSplitPinning D S) :
    RationalKostantStatement π ρ S M P L :=
  fun h hc b => RationalKostant.construction h hc b

end Langlands.Endoscopy.Weighted

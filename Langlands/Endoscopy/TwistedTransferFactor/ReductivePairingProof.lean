import Langlands.Endoscopy.TwistedTransferFactor.ReductivePairing
import Langlands.Endoscopy.TwistedTransferFactor.CocenterPairingProof
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusProof
import Langlands.GroupScheme.Rational.CenterQuotientModel
import Langlands.GroupScheme.Torus.ZExtensionPointSurjectivityProof
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.ZExtensionCommonDominationProof
import Langlands.GroupScheme.ZExtensionMorphismDominationProof

/-! # Descent of the reductive character and its laws

The torus correspondence enters the multiplication and boundary arguments
on the presenting torus. Its `IsTorus` witness supplies the pairing laws in each argument.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open TransferFactor LocalDuality CentreLattice

universe u

namespace CentralPairing

set_option backward.isDefEq.respectTransparency false

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {σ : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {P : TorusPairingFamily F K W}
  {hG : IsConnectedReductive G} {hH : IsConnectedReductive H}
  {a b : Cochain K W hG} {χ ψ : rationalPoints G →* ℂˣ}

omit [IsSepClosure F K] in
theorem cocycle_mul (ha : Cocycle σ hG a) (hb : Cocycle σ hG b) : Cocycle σ hG (a * b) := by
  intro w v
  rw [Pi.mul_apply, ha w v, hb w v, Pi.mul_apply, Pi.mul_apply]
  apply MonoidHom.ext
  intro x
  simp only [dualAct, MonoidHom.mul_apply, MonoidHom.comp_apply]
  exact mul_mul_mul_comm _ _ _ _

omit [IsSepClosure F K] in
theorem cocycle_boundary (σ : W →* (K ≃ₐ[F] K)) (hG : IsConnectedReductive G)
    (t : Points (fundamentalGroup F G K hG)) : Cocycle σ hG (boundary σ hG t) := by
  intro w v
  apply MonoidHom.ext
  intro x
  let ρ := fundamentalGroupGalois F G K hG
  change t (Multiplicative.ofAdd (ρ (σ (w * v))⁻¹ x.toAdd)) * (t x)⁻¹ =
    t (Multiplicative.ofAdd (ρ (σ w)⁻¹ x.toAdd)) * (t x)⁻¹ *
      (t (Multiplicative.ofAdd (ρ (σ v)⁻¹ (ρ (σ w)⁻¹ x.toAdd))) *
        (t (Multiplicative.ofAdd (ρ (σ w)⁻¹ x.toAdd)))⁻¹)
  rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply]
  rw [mul_comm _ ((t (Multiplicative.ofAdd (ρ (σ w)⁻¹ x.toAdd)))⁻¹),
    mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_comm]

theorem restrict_boundary (σ : W →* (K ≃ₐ[F] K)) (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) (f : G ⟶ H) (t : Points (fundamentalGroup F H K hH)) :
    restrict hG hH f (boundary σ hH t) =
      boundary σ hG (pull (fundamentalGroupMap F K G H hG hH f) t) := by
  funext w
  simp only [restrict, boundary, Function.comp_apply, map_mul, act_pull]
  rfl

private theorem torus_boundary (hP : Toral.IsTorusCorrespondence F K σ art P) (hT : IsTorus T.toGrp)
    (t : Points (fundamentalGroup F T.toGrp K hT.isConnectedReductive_of_fieldSplitting)) :
    torus P hT (boundary σ hT.isConnectedReductive_of_fieldSplitting t) = 1 := by
  let e := (torusToFundamental F K T hT).toLinearMap
  have he : pull e ∘ boundary σ hT.isConnectedReductive_of_fieldSplitting t =
      fun w => dualAct σ (cocharacterLattice.galoisRepresentation F K T) w (pull e t) *
        (pull e t)⁻¹ := by
    funext w
    simp only [Function.comp_apply, boundary, map_mul]
    congr 1
    apply MonoidHom.ext
    intro x
    exact congrArg (fun y => t (Multiplicative.ofAdd y))
      (LinearMap.congr_fun ((torusToFundamental F K T hT).isIntertwining' (σ w)⁻¹) x.toAdd).symm
  unfold torus
  rw [he, (hP.pairing T hT).coboundary]
  rfl

private theorem torus_mul (hP : Toral.IsTorusCorrespondence F K σ art P) (hT : IsTorus T.toGrp)
    {c d : Cochain K W hT.isConnectedReductive_of_fieldSplitting}
    (hc : Cocycle σ hT.isConnectedReductive_of_fieldSplitting c)
    (hd : Cocycle σ hT.isConnectedReductive_of_fieldSplitting d) :
    torus P hT (c * d) = torus P hT c * torus P hT d := by
  let e := (torusToFundamental F K T hT).toLinearMap
  have he : pull e ∘ (c * d) = (pull e ∘ c) * (pull e ∘ d) := rfl
  unfold torus
  rw [he, (hP.pairing T hT).map_mul _ _ (on_lattice hT hc) (on_lattice hT hd)]
  rfl

theorem via_cocycle (h : ViaTorus σ P hG a χ) : Cocycle σ hG a := by
  obtain ⟨T, hT, q, c, hc, rfl, _⟩ := h
  exact restrict_cocycle _ _ _ hc

/-- Pull back a presentation along a composite of group morphisms. -/
private theorem via_comp (hJ : IsConnectedReductive J) (hH : IsConnectedReductive H)
    (hG : IsConnectedReductive G) (r : J ⟶ H) (p : H ⟶ G)
    (h : ViaTorus σ P hH (restrict hH hG p a) (χ.comp (rationalPoints.map p))) :
    ViaTorus σ P hJ (restrict hJ hG (r ≫ p) a) (χ.comp (rationalPoints.map (r ≫ p))) := by
  rw [restrict_comp hJ hH, show χ.comp (rationalPoints.map (r ≫ p)) =
    (χ.comp (rationalPoints.map p)).comp (rationalPoints.map r) from
      MonoidHom.ext fun x => congrArg χ (pts_comp r p x)]
  exact via_pull hJ hH r h

private theorem surj (z : ZExtension G) : Function.Surjective (rationalPoints.map z.p) :=
  SimultaneousTransfer.rationalPoints_map_surjective_of_affinePoints z.p
    (zExtensionPointSurjectivity F F G z)

omit [Group W] in
/-- The restriction of the upstairs parameter to the kernel is identically one. -/
private theorem trivial_restriction (z : ZExtension G) (a : Cochain K W hG) :
    restrict z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
      z.isZExtension.source_reductive z.i (restrict z.isZExtension.source_reductive hG z.p a) = 1 := by
  obtain ⟨_, _, he⟩ := centralTorusFundamentalExactness.zExtension F K z
  funext w
  apply MonoidHom.ext
  intro x
  have h := LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self
    (fundamentalGroupMap F K z.Z.toGrp z.H
      z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
      z.isZExtension.source_reductive z.i) x.toAdd :
      _ ∈ LinearMap.ker (projection K z))
  exact (congrArg (fun y => a w (Multiplicative.ofAdd y)) h).trans (map_one (a w))

/-- The upstairs character kills the induced central kernel and descends. -/
private theorem at_exists (hP : Toral.IsTorusCorrespondence F K σ art P)
    (ha : Cocycle σ hG a) (z : ZExtension G) : ∃ χ, AtExtension σ P hG a χ z := by
  let hJ := z.isZExtension.source_reductive
  let hZ := z.isZExtension.induced.isTorus
  obtain ⟨ξ, hξ, _⟩ := via_unique hP hJ z.isZExtension.derived_simplyConnected _
    (restrict_cocycle hJ hG z.p ha)
  have hi := ((via_iff hP hZ _ _).mp (via_pull hZ.isConnectedReductive_of_fieldSplitting hJ z.i hξ)).2
  have ht := torus_boundary hP hZ 1
  have hb : boundary σ hZ.isConnectedReductive_of_fieldSplitting 1 = 1 := by
    funext w
    apply MonoidHom.ext
    intro x
    change (1 : ℂˣ) * 1⁻¹ = 1
    simp
  rw [hb] at ht
  rw [trivial_restriction, ht] at hi
  have hker : (rationalPoints.map z.p).ker ≤ ξ.ker := by
    rw [rationalPoints_ker_eq_range_of_fppfQuotient z.i z.p z.isZExtension.quotient]
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hi x
  let f := rationalPoints.map z.p
  let ψ := f.liftOfSurjective (surj z) ⟨ξ, hker⟩
  have hψ : ψ.comp f = ξ := MonoidHom.liftOfRightInverse_comp f _ _ ⟨ξ, hker⟩
  refine ⟨ψ, ?_⟩
  unfold AtExtension
  rw [hψ]
  exact hξ

/-- Compare two tests by pulling both back to a common dominating z-extension. -/
theorem at_equal (hP : Toral.IsTorusCorrespondence F K σ art P)
    (ha : Cocycle σ hG a) {z t : ZExtension G}
    (hz : AtExtension σ P hG a χ z) (ht : AtExtension σ P hG a ψ t) : χ = ψ := by
  obtain ⟨w, r, s, hr, hs⟩ := zExtensionCommonDomination F G hG z t
  let hw := w.isZExtension.source_reductive
  have h₁ := via_comp hw z.isZExtension.source_reductive hG r z.p hz
  have h₂ := via_comp hw t.isZExtension.source_reductive hG s t.p ht
  rw [hr] at h₁
  rw [hs] at h₂
  have he := (via_unique hP hw w.isZExtension.derived_simplyConnected _
    (restrict_cocycle hw hG w.p ha)).unique h₁ h₂
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := surj w x
  exact DFunLike.congr_fun he y

theorem pairs_iff (hP : Toral.IsTorusCorrespondence F K σ art P) (z : ZExtension G) :
    Pairs σ P hG a χ ↔ Cocycle σ hG a ∧ AtExtension σ P hG a χ z := by
  refine ⟨fun h => ⟨h.1, h.2 z⟩, fun ⟨ha, hz⟩ => ⟨ha, fun t => ?_⟩⟩
  obtain ⟨φ, ht⟩ := at_exists hP ha t
  rwa [at_equal hP ha hz ht]

theorem pairs_unique (hP : Toral.IsTorusCorrespondence F K σ art P) (ha : Cocycle σ hG a) :
    ∃! χ, Pairs σ P hG a χ := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  obtain ⟨φ, hz⟩ := at_exists hP ha z
  exact ⟨φ, (pairs_iff hP z).mpr ⟨ha, hz⟩, fun _ h => at_equal hP ha (h.2 z) hz⟩

theorem pairs_of_via (h : ViaTorus σ P hG a χ) : Pairs σ P hG a χ :=
  ⟨via_cocycle h, fun z => via_pull z.isZExtension.source_reductive hG z.p h⟩

theorem pairs_pull (hP : Toral.IsTorusCorrespondence F K σ art P) (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) (f : G ⟶ H) {c : Cochain K W hH} {φ : rationalPoints H →* ℂˣ}
    (h : Pairs σ P hH c φ) : Pairs σ P hG (restrict hG hH f c) (φ.comp (rationalPoints.map f)) := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  obtain ⟨t⟩ := zExtensionExistence F H hH
  obtain ⟨w, _, s, _, hs⟩ := zExtensionMorphismDomination F G H hG hH z t f
  have hw := via_comp w.isZExtension.source_reductive t.isZExtension.source_reductive hH
    s t.p (h.2 t)
  rw [hs, restrict_comp _ hG, show φ.comp (rationalPoints.map (w.p ≫ f)) =
    (φ.comp (rationalPoints.map f)).comp (rationalPoints.map w.p) from
      MonoidHom.ext fun x => congrArg φ (pts_comp w.p f x)] at hw
  exact (pairs_iff hP w).mpr ⟨restrict_cocycle _ _ _ h.1, hw⟩

/-- Use one and the same cocenter quotient for the two parameters. -/
private theorem via_mul (hP : Toral.IsTorusCorrespondence F K σ art P)
    (hs : HasSimplyConnectedDerivedGroup G) (h : ViaTorus σ P hG a χ) (k : ViaTorus σ P hG b ψ) :
    ViaTorus σ P hG (a * b) (χ * ψ) := by
  obtain ⟨D, i, hi, hsc⟩ := hs
  obtain ⟨T, q, _, hq, hT, _⟩ := cocenterQuotientExistence F G D i hG hi
  have hbij := (cocenterClasses torusFundamental F K G D hG i hi hsc T hT q hq).1
  have hs : HasSimplyConnectedDerivedGroup G := ⟨D, i, hi, hsc⟩
  obtain ⟨c, ⟨hc, he⟩, _⟩ := lift_unique hG hT.isConnectedReductive_of_fieldSplitting q hbij a
    (via_cocycle h)
  obtain ⟨d, ⟨hd, hf⟩, _⟩ := lift_unique hG hT.isConnectedReductive_of_fieldSplitting q hbij b
    (via_cocycle k)
  have hχ : χ = (torus P hT c).comp (rationalPoints.map q) :=
    (via_unique hP hG hs a (via_cocycle h)).unique h ⟨T, hT, q, c, hc, he, rfl⟩
  have hψ : ψ = (torus P hT d).comp (rationalPoints.map q) :=
    (via_unique hP hG hs b (via_cocycle k)).unique k ⟨T, hT, q, d, hd, hf, rfl⟩
  refine ⟨T, hT, q, c * d, cocycle_mul hc hd, ?_, ?_⟩
  · rw [← he, ← hf]
    rfl
  · rw [hχ, hψ, torus_mul hP hT hc hd]
    rfl

theorem pairs_mul (hP : Toral.IsTorusCorrespondence F K σ art P)
    (h : Pairs σ P hG a χ) (k : Pairs σ P hG b ψ) : Pairs σ P hG (a * b) (χ * ψ) :=
  ⟨cocycle_mul h.1 k.1, fun z => via_mul hP z.isZExtension.derived_simplyConnected (h.2 z) (k.2 z)⟩

private theorem via_boundary (hP : Toral.IsTorusCorrespondence F K σ art P)
    (hG : IsConnectedReductive G) (hs : HasSimplyConnectedDerivedGroup G)
    (t : Points (fundamentalGroup F G K hG)) : ViaTorus σ P hG (boundary σ hG t) 1 := by
  obtain ⟨D, i, hi, hsc⟩ := hs
  obtain ⟨T, q, _, hq, hT, _⟩ := cocenterQuotientExistence F G D i hG hi
  have hbij := (cocenterClasses torusFundamental F K G D hG i hi hsc T hT q hq).1
  obtain ⟨s, rfl⟩ := (pull_bijective _ hbij).2 t
  refine ⟨T, hT, q, boundary σ hT.isConnectedReductive_of_fieldSplitting s,
    cocycle_boundary _ _ _, restrict_boundary _ _ _ _ _, ?_⟩
  rw [torus_boundary hP hT]
  rfl

theorem pairs_boundary (hP : Toral.IsTorusCorrespondence F K σ art P) (hG : IsConnectedReductive G)
    (t : Points (fundamentalGroup F G K hG)) : Pairs σ P hG (boundary σ hG t) 1 := by
  refine ⟨cocycle_boundary _ _ _, fun z => ?_⟩
  unfold AtExtension
  rw [restrict_boundary]
  exact via_boundary hP z.isZExtension.source_reductive z.isZExtension.derived_simplyConnected _

end CentralPairing

open CentralPairing

/-- The group law and naturality of the descended Langlands character. -/
theorem reductivePairing : ReductivePairingStatement.{u} := by
  intro F K W _ _ _ _ _ σ art P hP G hG
  exact ⟨fun _ => pairs_unique hP, fun _ _ => pairs_iff hP, fun _ _ => pairs_of_via,
    fun _ hH f _ _ => pairs_pull hP hG hH f, fun _ _ _ _ => pairs_mul hP, pairs_boundary hP hG⟩

end Langlands.Endoscopy.TwistedTransferFactor

import Langlands.Endoscopy.TwistedTransferFactor.CocenterPairing
import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.Endoscopy.LocalDuality.CocenterInvariantProof

/-! # Independence of the torus presentation of a dual central parameter

In `torus_natural` the source and target of the morphism both carry proofs of `IsTorus`. These
supply the two hypotheses of naturality in `TransferFactor.Toral.IsTorusCorrespondence`.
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

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [Group W]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Composition evaluated at a rational point. -/
theorem pts_comp (f : G ⟶ H) (g : H ⟶ J) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  change x ≫ f.hom.hom ≫ g.hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Category.assoc]

theorem pts_id (x : rationalPoints G) : rationalPoints.map (𝟙 G) x = x := by
  change x ≫ 𝟙 _ = x
  rw [Category.comp_id]

variable [IsSepClosure F K] {σ : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ}
  {P : TorusPairingFamily F K W}

omit [Group W] in
theorem restrict_comp (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (hJ : IsConnectedReductive J) (f : G ⟶ H) (g : H ⟶ J) (c : Cochain K W hJ) :
    restrict hG hJ (f ≫ g) c = restrict hG hH f (restrict hH hJ g c) := by
  funext w
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => c w (Multiplicative.ofAdd x)) (LinearMap.congr_fun
    ((algebraicFundamentalGroupFunctor F K).2 G H J hG hH hJ
      (chosenChoice F G hG) (chosenChoice F H hH) (chosenChoice F J hJ) f g) y.toAdd).symm

omit [Group W] in
theorem restrict_id (hG : IsConnectedReductive G) (c : Cochain K W hG) :
    restrict hG hG (𝟙 G) c = c := by
  let a := chosenChoice F G hG
  have he := ((algebraicFundamentalGroupFunctor F K).1 G hG a a).trans
    ((algebraicFundamentalGroupComparison F K G hG).2.1 a)
  funext w
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => c w (Multiplicative.ofAdd x)) (LinearMap.congr_fun he y.toAdd)

theorem act_pull (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) (σ : W →* (K ≃ₐ[F] K)) (w : W) (t : Points (fundamentalGroup F H K hH)) :
    pull (fundamentalGroupMap F K G H hG hH f) (dualAct σ (fundamentalGroupGalois F H K hH) w t) =
      dualAct σ (fundamentalGroupGalois F G K hG) w (pull (fundamentalGroupMap F K G H hG hH f) t) := by
  apply MonoidHom.ext
  intro y
  have h := (algebraicFundamentalGroupMap F K G H hG hH
    (chosenChoice F G hG) (chosenChoice F H hH) f).2.2.1 (σ w)⁻¹ y.toAdd
  exact congrArg (fun x => t (Multiplicative.ofAdd x)) h.symm

theorem restrict_cocycle (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) {c : Cochain K W hH} (hc : Cocycle σ hH c) :
    Cocycle σ hG (restrict hG hH f c) := by
  intro w v
  simp only [restrict, Function.comp_apply, hc w v, map_mul, act_pull]

theorem pull_bijective {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N) (hp : Function.Bijective p) : Function.Bijective (pull p) := by
  let e := LinearEquiv.ofBijective p hp
  have hl : Function.LeftInverse (pull e.symm.toLinearMap) (pull p) := by
    intro t
    apply MonoidHom.ext
    intro y
    exact congrArg (fun x => t (Multiplicative.ofAdd x)) (e.apply_symm_apply y.toAdd)
  have hr : Function.RightInverse (pull e.symm.toLinearMap) (pull p) := by
    intro t
    apply MonoidHom.ext
    intro y
    exact congrArg (fun x => t (Multiplicative.ofAdd x)) (e.symm_apply_apply y.toAdd)
  exact ⟨hl.injective, hr.surjective⟩

/-- A morphism inducing an isomorphism on fundamental groups gives unique lifts of cocycles. -/
theorem lift_unique (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) (hf : Function.Bijective (fundamentalGroupMap F K G H hG hH f))
    (a : Cochain K W hG) (ha : Cocycle σ hG a) :
    ∃! b : Cochain K W hH, Cocycle σ hH b ∧ restrict hG hH f b = a := by
  have h := pull_bijective _ hf
  choose b hb using fun w => h.2 (a w)
  refine ⟨b, ⟨?_, funext hb⟩, ?_⟩
  · intro w v
    apply h.1
    rw [map_mul, act_pull, hb, hb, hb, ha w v]
  · intro c hc
    funext w
    exact h.1 ((congrFun hc.2 w).trans (hb w).symm)

theorem on_lattice (hT : IsTorus T.toGrp)
    {b : Cochain K W hT.isConnectedReductive_of_fieldSplitting}
    (hb : Cocycle σ hT.isConnectedReductive_of_fieldSplitting b) :
    IsDualCocycle σ (cocharacterLattice.galoisRepresentation F K T)
      ((pull (torusToFundamental F K T hT).toLinearMap) ∘ b) := by
  intro w v
  simp only [Function.comp_apply, hb w v, map_mul]
  congr 1
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => b v (Multiplicative.ofAdd x))
    (LinearMap.congr_fun ((torusToFundamental F K T hT).isIntertwining' (σ w)⁻¹) y.toAdd).symm

/-- Naturality of the torus pairing in the fundamental group model. -/
theorem torus_natural (hP : Toral.IsTorusCorrespondence F K σ art P)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (g : T ⟶ U)
    {b : Cochain K W hU.isConnectedReductive_of_fieldSplitting}
    (hb : Cocycle σ hU.isConnectedReductive_of_fieldSplitting b) :
    torus P hT (restrict hT.isConnectedReductive_of_fieldSplitting
      hU.isConnectedReductive_of_fieldSplitting (CommGroupScheme.groupHom g) b) =
    (torus P hU b).comp (rationalPoints.map (CommGroupScheme.groupHom g)) := by
  let c := pull (torusToFundamental F K U hU).toLinearMap ∘ b
  have hlat : pull (torusToFundamental F K T hT).toLinearMap ∘
      restrict hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting
        (CommGroupScheme.groupHom g) b =
      fun w => (c w).comp (cocharacterMap F K g).toMultiplicative := by
    funext w
    apply MonoidHom.ext
    intro y
    have hfac := (torusFundamental F K T hT).2.2 U.toGrp hU.isConnectedReductive_of_fieldSplitting
      (wholeTorusChoice F U hU) g y.toAdd
    rw [show (wholeTorusChoice F U hU).inclusion = 𝟙 _ from rfl, Category.comp_id] at hfac
    exact congrArg (fun x => b w (Multiplicative.ofAdd x)) hfac
  unfold torus
  rw [hlat, hP.natural T U hT hU g c (on_lattice hU hb)]
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, GaloisPointComparison.rationalCoeffEquiv_map]
  rfl

theorem via_unique (hP : Toral.IsTorusCorrespondence F K σ art P) (hG : IsConnectedReductive G)
    (hs : HasSimplyConnectedDerivedGroup G) (a : Cochain K W hG) (ha : Cocycle σ hG a) :
    ∃! χ, ViaTorus σ P hG a χ := by
  obtain ⟨D, d, hd, hsc⟩ := hs
  obtain ⟨T, q, _, hq, hT, _⟩ := cocenterQuotientExistence F G D d hG hd
  have hbij := (cocenterClasses torusFundamental F K G D hG d hd hsc T hT q hq).1
  obtain ⟨b, ⟨hb, he⟩, hu⟩ := lift_unique hG hT.isConnectedReductive_of_fieldSplitting q hbij a ha
  refine ⟨(torus P hT b).comp (rationalPoints.map q), ⟨T, hT, q, b, hb, he, rfl⟩, ?_⟩
  rintro χ ⟨U, hU, f, c, hc, hf, rfl⟩
  obtain ⟨g, rfl⟩ := exists_factor_cocenterQuotient F hG hd q hq hT hU f
  rw [restrict_comp hG hT.isConnectedReductive_of_fieldSplitting] at hf
  have hbc := hu _ ⟨restrict_cocycle _ _ _ hc, hf⟩
  rw [← hbc, torus_natural hP hT hU g hc]
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, pts_comp]

theorem via_iff (hP : Toral.IsTorusCorrespondence F K σ art P) (hT : IsTorus T.toGrp)
    (b : Cochain K W hT.isConnectedReductive_of_fieldSplitting) (χ : rationalPoints T.toGrp →* ℂˣ) :
    ViaTorus σ P hT.isConnectedReductive_of_fieldSplitting b χ ↔
      Cocycle σ hT.isConnectedReductive_of_fieldSplitting b ∧ χ = torus P hT b := by
  constructor
  · rintro ⟨U, hU, g, c, hc, rfl, rfl⟩
    exact ⟨restrict_cocycle _ _ g hc, (torus_natural hP hT hU (Additive.ofMul g) hc).symm⟩
  · rintro ⟨hb, rfl⟩
    refine ⟨T, hT, 𝟙 _, b, hb, restrict_id _ _, ?_⟩
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply, pts_id]

theorem via_pull (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) {c : Cochain K W hH} {χ : rationalPoints H →* ℂˣ}
    (h : ViaTorus σ P hH c χ) :
    ViaTorus σ P hG (restrict hG hH f c) (χ.comp (rationalPoints.map f)) := by
  obtain ⟨T, hT, q, b, hb, rfl, rfl⟩ := h
  refine ⟨T, hT, f ≫ q, b, hb, restrict_comp hG hH _ f q b, ?_⟩
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, pts_comp]

end CentralPairing

open CentralPairing

/-- The classical pairing by torus presentations. -/
theorem cocenterPairing : CocenterPairingStatement.{u} := by
  intro F K W _ _ _ _ _ σ art P hP
  exact ⟨fun _ => via_unique hP, fun _ => via_iff hP, fun _ _ hG hH f _ _ => via_pull hG hH f⟩

end Langlands.Endoscopy.TwistedTransferFactor

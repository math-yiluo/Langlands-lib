import Langlands.Endoscopy.MW.CharacterComparison
import Langlands.Endoscopy.MW.CharacterExtensionProof

/-! # Proof of the character comparison by restriction to a cocenter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Parameter Generic Data TwistedTransferFactor CentralPairing
open LocalDuality AlgebraicFundamentalGroup Multiplicative

namespace CharacterComparison

variable {F : Type} [Field F] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)

private theorem cocycle (a : CentralParameters ρ hG) :
    Cocycle ρ.toMonoidHom hG (centralCochain ρ hG a) :=
  a.property

variable [CharZero F] [TopologicalSpace F] (L : TorusLaw ρ)
  (P : TransferFactor.TorusPairingFamily F (AlgebraicClosure F) W)

omit [TopologicalSpace F] in
private theorem on_cocharacters (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (hU : IsTorus U.toGrp) (c : CentralPairing.Cochain (AlgebraicClosure F) W
      hU.isConnectedReductive_of_fieldSplitting)
    (hc : Cocycle ρ.toMonoidHom hU.isConnectedReductive_of_fieldSplitting c) :
    TransferFactor.IsDualCocycle ρ.toMonoidHom
      (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) U)
      (CentreLattice.pull (torusToFundamental F (AlgebraicClosure F) U hU).toLinearMap ∘ c) := by
  intro w v
  let f := torusToFundamental F (AlgebraicClosure F) U hU
  rw [Function.comp_apply, hc, map_mul]
  congr 1
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => c v (ofAdd x))
    (LinearMap.congr_fun (f.isIntertwining' (ρ w)⁻¹) y.toAdd).symm

set_option maxHeartbeats 600000 in
private theorem pullback (hP : TorusAgreement ρ L P) (art)
    (h : TransferFactor.IsTorusCorrespondence F (AlgebraicClosure F) ρ.toMonoidHom art P) :
    TorusPullbackAgreement ρ L P := by
  intro T U hT hU g b c hc e
  rw [hP, ← e]
  let K := AlgebraicClosure F
  let d := CentreLattice.pull (torusToFundamental F K U hU).toLinearMap ∘ c
  have hd : CentreLattice.pull (torusToFundamental F K T hT).toLinearMap ∘
        restrict hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting
          (CommGroupScheme.groupHom g) c =
      fun w => (d w).comp (TransferFactor.cocharacterMap F K g).toMultiplicative := by
    funext w
    apply MonoidHom.ext
    intro y
    have hy := (torusFundamental F K T hT).2.2 U.toGrp hU.isConnectedReductive_of_fieldSplitting
      (wholeTorusChoice F U hU) g y.toAdd
    erw [show (wholeTorusChoice F U hU).inclusion = 𝟙 U.toGrp from rfl, Category.comp_id] at hy
    exact congrArg (fun x => c w (ofAdd x)) hy
  unfold torus
  rw [hd, h.natural T U g d (on_cocharacters ρ U hU c hc)]
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    GaloisPointComparison.rationalCoeffEquiv_map, Abelianization.map_of]
  rfl

variable [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
  (R : CharacterFamily ρ)

private theorem presentation (hP : TorusAgreement ρ L P) (hR : ExtendsLaw ρ L R)
    (a : CentralParameters ρ hG) (z : ZExtension G) (χ : rationalPoints G →* ℂˣ) :
    ContinuousPresentation ρ hG P a χ z ↔ χ = R G hG a := by
  obtain ⟨hp, hs, he⟩ := (characterExtension_spec ρ L).2 R hR G hG a z
  constructor
  · rintro ⟨T, hT, q, b, hb, hχ⟩
    rw [← hP] at hχ
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact (DFunLike.congr_fun hχ y).symm.trans (he T hT q b hb y).symm
  · rintro rfl
    obtain ⟨T, hT, q, b, hb⟩ := hp
    refine ⟨T, hT, q, b, hb, ?_⟩
    rw [← hP]
    exact MonoidHom.ext fun y => (he T hT q b hb y).symm

private theorem pairs (hP : TorusAgreement ρ L P) (hR : ExtendsLaw ρ L R)
    (a : CentralParameters ρ hG) :
    Pairs ρ.toMonoidHom P hG (centralCochain ρ hG a) (R G hG a) := by
  refine ⟨cocycle ρ hG a, fun z => ?_⟩
  obtain ⟨T, hT, q, b, hb, hχ⟩ := (presentation ρ hG L P R hP hR a z _).2 rfl
  exact ⟨T, hT, q, centralCochain ρ _ b, cocycle ρ _ b,
    congrArg (centralCochain ρ z.isZExtension.source_reductive) hb, hχ⟩

omit [CharZero F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [TopologicalSpace W] [Group W] in
private theorem restrict_injective {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (f : G ⟶ H)
    (hf : Function.Surjective (fundamentalGroupMap F (AlgebraicClosure F) G H hG hH f)) :
    Function.Injective (restrict (K := AlgebraicClosure F) (W := W) hG hH f) := by
  intro b c h
  funext w
  apply MonoidHom.ext
  intro y
  obtain ⟨x, hx⟩ := hf y.toAdd
  change b w (ofAdd y.toAdd) = c w (ofAdd y.toAdd)
  rw [← hx]
  exact DFunLike.congr_fun (congrFun h w) (ofAdd x)

omit [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [TopologicalSpace W] [Group W] in
private theorem restrict_comp {H J : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (hJ : IsConnectedReductive J) (f : G ⟶ H) (g : H ⟶ J)
    (c : CentralPairing.Cochain (AlgebraicClosure F) W hJ) :
    restrict hG hH f (restrict hH hJ g c) = restrict hG hJ (f ≫ g) c := by
  have h := (algebraicFundamentalGroupFunctor F (AlgebraicClosure F)).2 G H J hG hH hJ
    (chosenChoice F G hG) (chosenChoice F H hH) (chosenChoice F J hJ) f g
  funext w
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => c w (ofAdd x)) (LinearMap.congr_fun h y.toAdd)

set_option maxHeartbeats 900000 in
private theorem unique (hp : TorusPullbackAgreement ρ L P) (hR : ExtendsLaw ρ L R)
    (a : CentralParameters ρ hG) (χ : rationalPoints G →* ℂˣ)
    (hχ : Pairs ρ.toMonoidHom P hG (centralCochain ρ hG a) χ) : χ = R G hG a := by
  let z := Classical.choice (zExtensionExistence F G hG)
  let hH := z.isZExtension.source_reductive
  obtain ⟨D, d, hd, hD⟩ := z.isZExtension.derived_simplyConnected
  obtain ⟨T, q, -, hq, hT, -⟩ := cocenterQuotientExistence F z.H D d hH hd
  let ht := hT.isConnectedReductive_of_fieldSplitting
  obtain ⟨b, hb⟩ := ((weilPullback_spec ρ z.H G hH hG).2.2.2.2
    D d hd hD T hT q hq).1.2 (pullParameter ρ hH hG z.p a)
  obtain ⟨U, hU, f, c, hc, he, hval⟩ := hχ.2 z
  obtain ⟨g, rfl⟩ := exists_factor_cocenterQuotient F hH hd q hq hT hU f
  have hsurj := (cocenterClasses torusFundamental F (AlgebraicClosure F)
    z.H D hH d hd hD T hT q hq).1.2
  have heq : restrict ht hU.isConnectedReductive_of_fieldSplitting
      (CommGroupScheme.groupHom g) c = centralCochain ρ ht b := by
    apply restrict_injective hH ht q hsurj
    rw [restrict_comp, he]
    exact congrArg (centralCochain ρ hH) hb.symm
  have hv := hp T U hT hU g b c hc heq
  obtain ⟨-, hs, heval⟩ := (characterExtension_spec ρ L).2 R hR G hG a z
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  rw [heval T hT q b hb y, hv, MonoidHom.comp_apply]
  have eq := DFunLike.congr_fun hval y
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] at eq ⊢
  exact eq.symm

omit [CharZero F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F] in
private theorem normalize_twice (n : Convention) (χ : rationalPoints G →* ℂˣ) :
    n.normalize (n.normalize χ) = χ := by
  cases n
  · rfl
  · exact inv_inv χ

end CharacterComparison

open CharacterComparison
attribute [local instance] TwistedTransferFactor.pointsTopology

theorem characterComparison_spec : CharacterComparisonStatement := by
  intro F _ _ _ _ _ _ _ W _ _ ρ L P hP
  refine ⟨pullback ρ L P hP, ?_⟩
  intro R hR G hG a
  have h := pairs ρ hG L P R hP hR a
  refine ⟨presentation ρ hG L P R hP hR a, h, ?_, ?_⟩
  · intro hp χ
    exact ⟨unique ρ hG L P R hp hR a χ, fun e => e.symm ▸ h⟩
  intro _ _ d ω hω b hb M e m hm n
  rw [hω a b hb]
  have hn : Omega P n e m (n.normalize (R G hG a)) := by
    refine ⟨centralCochain ρ hG a, hm, ?_⟩
    unfold Corresponds
    rwa [normalize_twice]
  refine ⟨hn, fun hp χ => ⟨?_, fun he => he.symm ▸ hn⟩⟩
  rintro ⟨c, hc, hχ⟩
  have hca : c = centralCochain ρ hG a :=
    funext fun w => e.embedding.injective ((hc w).trans (hm w).symm)
  subst c
  rw [← unique ρ hG L P R hp hR a (n.normalize χ) hχ, normalize_twice]

end Langlands.Endoscopy.MW

import Langlands.AlgebraicGeometry.ArtinSchreierInfinityFactorization
import Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport
import WeilConjectures.AlgebraicGeometry.Locally.LocallyConstantTorsionLocalAcyclicity
import WeilConjectures.AlgebraicGeometry.Smooth.SmoothLocalAcyclicity
import WeilConjectures.ConstructibleSheaf.Monoidal
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Forget
import Mathlib.Algebra.CharP.CharAndCard

/-!
# Local acyclicity of the Artin–Schreier covering near infinity

Let `k` be a finite field with `q` elements, `Y₀` a scheme over `k`, `z` a function on `Y₀`, and
`T` a finite ring in which `q` is invertible. On the open `W₁ = D(x)` of `𝔸¹_{Y₀}`, the base
change `κ : N ⟶ W₁` of the covering `β` of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityCover`
along `ζ = z / x` carries the action of `k`. This file shows that the projection `W₁ ⟶ Y₀` is
locally acyclic relative to the underlying abelian sheaf of every isotypic component of
`κ_* T`. The argument assumes three transport properties of local acyclicity, stated in
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`: retracts, finite direct images and
universal homeomorphisms.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Etale

section Smooth

variable {T : Type (u + 1)} [CommRing T]

/-- The underlying abelian sheaf of an étale sheaf of `T`-modules. -/
abbrev forgetSheaf {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).obj F

/-- **Smooth local acyclicity for torsion local systems.** Let `f : X ⟶ S` be smooth and `F` a
locally constant étale sheaf of `T`-modules, where `n = 0` in `T` for some `n > 0` which is a
unit on `X`. Then `f` is locally acyclic relative to the underlying abelian sheaf of `F`. -/
theorem isLocallyAcyclicRelative_forgetSheaf_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (n : ℕ) (hn : 0 < n) (hnT : (n : T) = 0) (hunit : IsUnit (n : Γ(X, ⊤)))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} T)) [Scheme.IsLocallyConstantSheaf F] :
    IsLocallyAcyclicRelative f (forgetSheaf F) := by
  let U := forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1}
  have hkill (M : ModuleCat.{u + 1} T) (m : M) : n • m = 0 := by
    rw [← Nat.cast_smul_eq_nsmul T, hnT, zero_smul]
  have : Scheme.IsLocallyConstantSheaf (forgetSheaf F) := by
    obtain ⟨d⟩ := Scheme.IsLocallyConstantSheaf.nonempty_locallyConstantDatum (F := F)
    refine ⟨⟨⟨d.cover, fun i ↦ ?_⟩⟩⟩
    let := d.isConstant i
    have : GrothendieckTopology.PreservesSheafification
        (X.smallEtaleTopology.over (d.cover.etalePrecoverageToEtale i)) U :=
      GrothendieckTopology.instPreservesSheafification _ _
    change ((sheafCompose (X.smallEtaleTopology.over (d.cover.etalePrecoverageToEtale i))
      U).obj (F.over (d.cover.etalePrecoverageToEtale i))).IsConstant _
    infer_instance
  apply isLocallyAcyclicRelative_of_locallyConstant_torsion f (smooth_localAcyclicity f).2
  intro K _ _ x m
  have : LocallySmall.{u} X.Etale := locallySmall_self _
  have : PreservesFilteredColimitsOfSize.{u, u} U :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  let e := ((Scheme.pointSmallEtale x).sheafFiberCompIso U).app F
  have hm : n • m = 0 := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    simpa only [map_nsmul, map_zero] using
      hkill (((Scheme.pointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} T)).obj F)
        (e.hom m)
  refine ⟨isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hm⟩, ?_⟩
  by_cases hc : ringChar (X.residueField (x default)) = 0
  · exact Or.inl hc
  · apply Or.inr
    have hu : IsUnit (n : X.residueField (x default)) := by
      simpa only [map_natCast] using hunit.map
        (X.presheaf.germ ⊤ (x default) trivial ≫ X.residue (x default)).hom
    have hp : (ringChar (X.residueField (x default))).Prime :=
      (CharP.char_is_prime_or_zero (X.residueField (x default)) _).resolve_right hc
    have hnd : ¬ ringChar (X.residueField (x default)) ∣ n := fun h ↦
      hu.ne_zero ((ringChar.spec _ n).2 h)
    exact ((hp.coprime_iff_not_dvd.2 hnd).symm).coprime_dvd_left
      (addOrderOf_dvd_of_nsmul_eq_zero hm)

/-- In a finite ring in which `#k` is invertible, the characteristic is a unit on every scheme
over `Spec k`. -/
lemma isUnit_ringChar_appTop {k : Type u} [Field k] [Fintype k] [Finite T]
    [Invertible (Fintype.card k : T)] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    IsUnit ((ringChar T : ℕ) : Γ(X, ⊤)) := by
  have := Fintype.ofFinite T
  have hp : (ringChar k).Prime := ringChar_prime
  have := Fact.mk hp
  have hpq : ringChar k ∣ Fintype.card k := (ringChar.spec k _).1 (Nat.cast_card_eq_zero k)
  obtain ⟨m, hm⟩ := hpq
  have hpT : IsUnit ((ringChar k : ℕ) : T) := by
    have h := isUnit_of_invertible (Fintype.card k : T)
    rw [hm, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hnd : ¬ ringChar k ∣ ringChar T := (isUnit_iff_not_dvd_char T _).1 hpT
  have hk : IsUnit ((ringChar T : ℕ) : k) := Ne.isUnit fun h ↦ hnd ((ringChar.spec k _).1 h)
  simpa only [map_natCast] using hk.map (constantsHom k f)

lemma ringChar_pos [Finite T] : 0 < ringChar T :=
  Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite T _)

end Smooth

section InfinityFactor

variable {k : Type u} [Field k] [Fintype k] {Y₀ : Scheme.{u}} (c : Y₀ ⟶ Spec (.of k))
  (z : Γ(Y₀, ⊤))

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The action of `a ∈ k` on `N`, the base change of `σ_a`. -/
def infinityFactorCoverAction (a : k) : infinityFactorCover c z ⟶ infinityFactorCover c z :=
  (isPullback_infinityFactorCover c z).lift
    (pullback.fst _ _ ≫ infinityCoverAction k a) (infinityFactorCoverMap c z)
    (by rw [Category.assoc, infinityCoverAction_comp_infinityCoverMap,
      (isPullback_infinityFactorCover c z).w])

@[reassoc (attr := simp)]
lemma infinityFactorCoverAction_fst (a : k) :
    infinityFactorCoverAction c z a ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ infinityCoverAction k a :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma infinityFactorCoverAction_comp (a : k) :
    infinityFactorCoverAction c z a ≫ infinityFactorCoverMap c z = infinityFactorCoverMap c z :=
  IsPullback.lift_snd _ _ _ _

lemma infinityFactorCoverAction_add (a b : k) :
    infinityFactorCoverAction c z (a + b) =
      infinityFactorCoverAction c z a ≫ infinityFactorCoverAction c z b := by
  refine (isPullback_infinityFactorCover c z).hom_ext ?_ ?_
  · simp only [Category.assoc, infinityFactorCoverAction_fst, infinityFactorCoverAction_fst_assoc,
      infinityCoverAction_add]
  · simp only [Category.assoc, infinityFactorCoverAction_comp]

variable {T : Type (u + 1)} [CommRing T] [Finite T] [Invertible (Fintype.card k : T)]

/-- The pullback along `ζ` of the `ψ`-isotypic component of `β_* T` is the `ψ`-isotypic
component of `κ_* T`. -/
def infinityFactorIsotypicIso (ψ : AddChar k T) :
    (infinityFactorZeta c z)^*[ModuleCat.{u + 1} T].obj
        (image (isotypicIdempotent (infinityCoverMap k) (infinityCoverAction k)
          infinityCoverAction_comp_infinityCoverMap ψ)) ≅
      image (isotypicIdempotent (infinityFactorCoverMap c z) (infinityFactorCoverAction c z)
        (infinityFactorCoverAction_comp c z) ψ) :=
  upperStarImageIsotypicIdempotentIso (infinityCoverMap k) (infinityFactorZeta c z)
    (infinityFactorCoverMap c z) (pullback.fst _ _) (isPullback_infinityFactorCover c z)
    (infinityCoverAction k) infinityCoverAction_comp_infinityCoverMap
    (infinityFactorCoverAction c z) (infinityFactorCoverAction_comp c z)
    (infinityFactorCoverAction_fst c z) ψ

/-- **Local acyclicity on `W₁`.** Assuming the transport of local acyclicity to retracts,
finite direct images and along universal homeomorphisms, the projection `W₁ ⟶ Y₀` is locally
acyclic relative to the underlying abelian sheaf of the `ψ`-isotypic component of `κ_* T`. -/
theorem isLocallyAcyclicRelative_image_isotypicIdempotent_infinityFactor
    (hR : LocallyAcyclicRetractStatement.{u}) (hF : LocallyAcyclicFiniteDirectImageStatement.{u})
    (hU : LocallyAcyclicUniversalHomeomorphismStatement.{u}) (ψ : AddChar k T) :
    IsLocallyAcyclicRelative ((infinityFactorSource Y₀).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)
      (forgetSheaf (image (isotypicIdempotent (infinityFactorCoverMap c z)
        (infinityFactorCoverAction c z) (infinityFactorCoverAction_comp c z) ψ))) := by
  intro Ω _ _ x
  let Φ := sheafCompose (infinityFactorSource Y₀).toScheme.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})
  have hret := image_ι_comp_factorThruImage_isotypicIdempotent (infinityFactorCoverMap c z)
    (infinityFactorCoverAction c z) (infinityFactorCoverAction_comp c z) ψ
    (infinityFactorCoverAction_add c z)
  refine hR _ x _ _ (Φ.map (image.ι _)) (Φ.map (factorThruImage _))
    (by rw [← Φ.map_comp, hret, Φ.map_id]) ?_
  refine hF (infinityFactorCoverMap c z) _ x (forgetSheaf (𝟙_ _)) fun n _ ↦ ?_
  rw [infinityFactorCoverMap_over]
  let ρ := pullback.snd (infinityCoverFrobenius k) (infinityFactorBaseMap c z)
  let eH : (ρ)^*[AddCommGrpCat.{u + 1}].obj (forgetSheaf (𝟙_ _)) ≅ forgetSheaf (𝟙_ _) :=
    asIso (upperStarForget₂Comparison T ρ (𝟙_ _)) ≪≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).mapIso
        (Functor.Monoidal.εIso (ρ)^*[ModuleCat.{u + 1} T]).symm
  refine hR _ n _ _ eH.inv eH.hom eH.inv_hom_id ?_
  refine (hU ρ _ n _).2 ?_
  exact isLocallyAcyclicRelative_forgetSheaf_of_smooth _ (ringChar T) ringChar_pos
    (ringChar.Nat.cast_ringChar) (isUnit_ringChar_appTop
      ((infinityFactorBase k z).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c)) (𝟙_ _) _ _

end InfinityFactor

end Langlands.AlgebraicGeometry

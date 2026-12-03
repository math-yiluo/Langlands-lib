import Langlands.Geometry.Building.Admissible.ScalarExtensionStatement
import Langlands.Geometry.Building.Admissible.ScalarExtension.Rescale
import Langlands.Geometry.Building.Admissible.ScalarExtension.FixedRestriction
import Langlands.Geometry.Building.Admissible.FiniteUnramifiedExtensionValuation
import Langlands.Geometry.Building.UnramifiedValuationDescentReduction
import Langlands.Geometry.Building.UnramifiedFiltrationSharpFixer
import Langlands.Geometry.Building.ApartmentQuotientComparison
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.FieldTheory.HenselianAutomorphismValuation
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.GroupScheme.Rational.TorusCentralizerTorusComparison
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing

/-! # The finite Galois scalar-extension embedding over the maximal unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private theorem order_mul {k : Type u} [Field k]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (a a' : kˣ) :
    IntegerValuation.order v (a * a') = IntegerValuation.order v a + IntegerValuation.order v a' := by
  simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]

private def scaledUnitsOrder {k : Type u} [Field k]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (c : ℝ) : kˣ →* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (c * IntegerValuation.order v a)
  map_one' := by
    simp [IntegerValuation.order]
  map_mul' a a' := by
    rw [order_mul, mul_add, ofAdd_add]

private theorem order_ext {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    (v : Valuation k (WithZero (Multiplicative ℤ)))
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (e : ℕ)
    (he : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e) (a : kˣ) :
    IntegerValuation.order vℓ (Units.map (algebraMap k ℓ).toMonoidHom a) =
      (e : ℝ) * IntegerValuation.order v a := by
  simp only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, he, WithZero.log_pow, nsmul_eq_mul,
    Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_neg]

private theorem order_galois (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ℓ : Type u} [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ] (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ)))
    (hvℓ : Function.Surjective vℓ) (e : ℕ)
    (he : ∀ a : inertiaFixedField F,
      vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e)
    (σ : ℓ ≃ₐ[inertiaFixedField F] ℓ) (a : ℓˣ) :
    IntegerValuation.order vℓ (Units.map σ.toMonoidHom a) = IntegerValuation.order vℓ a := by
  have ⟨hH, hR⟩ :=
    MaximalUnramified.valuationSubring_henselian_and_residue_isAlgClosed_of_pow F ℓ vℓ e he
  have h := Langlands.FieldTheory.isEquiv_comap_ringEquiv vℓ σ.toRingEquiv
  have hval := Langlands.Global.AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective h
    (hvℓ.comp σ.surjective) hvℓ
  have ha := congrArg (fun v : Valuation ℓ (WithZero (Multiplicative ℤ)) => v (a : ℓ)) hval
  simp only [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, Units.coe_map]
  rw [show vℓ (σ.toMonoidHom (a : ℓ)) = vℓ a from ha]

private theorem scalarExtensionDirection_eq_descent {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (s : S ⟶ T) (hS : IsSplitTorus S.toGrp) :
    scalarExtensionDirection ℓ s = descentCocharacterMap k ℓ s hS := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul r ξ =>
    rw [descentCocharacterMap_tmul, ← cocharacterLattice.baseChange_comp]
    rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw]

section Uniqueness

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ} {D : KPApartmentData i ω}

private theorem apartment_eq_self_of_translation_and_normalizer (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (f : D.Apartment → D.Apartment)
    (hf : ∀ (x : D.Apartment) (w : V S), f ((rootAnnihilator i).mkQ w +ᵥ x) =
      (rootAnnihilator i).mkQ w +ᵥ f x)
    (hN : ∀ (n : normalizerPoints i) (x : D.Apartment), f (n • x) = n • f x) :
    ∀ x, f x = x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty D.Apartment)
  obtain ⟨w, hw⟩ := D.equipollent_of_mem x₀.mem (f x₀).mem
  have h₀ : f x₀ = (rootAnnihilator i).mkQ w +ᵥ x₀ := KPApartmentData.Apartment.ext hw
  have htranslate (x : D.Apartment) : f x = (rootAnnihilator i).mkQ w +ᵥ x := by
    obtain ⟨v, hv⟩ := D.equipollent_of_mem x₀.mem x.mem
    have hx : x = (rootAnnihilator i).mkQ v +ᵥ x₀ := KPApartmentData.Apartment.ext hv
    rw [hx, hf, h₀, ← add_vadd, add_comm, add_vadd]
  have hfix (n : normalizerPoints i) : n • w - w ∈ rootAnnihilator i := by
    have h := (hN n x₀).symm.trans (htranslate (n • x₀))
    rw [h₀, KPApartmentData.smul_vadd, Submodule.mkQ_apply, translationAction_mk] at h
    exact (n • x₀).isValuation.vadd_eq_vadd_iff.mp (congrArg KPApartmentData.Apartment.val h)
  have hw₀ : w ∈ rootAnnihilator i := by
    rw [mem_rootAnnihilator]
    intro a ha
    obtain ⟨g, hg, hgval⟩ := x₀.isValuation.exists_ne_top ha
    have hg₁ : g ≠ 1 := fun h => hgval ((x₀.isValuation.eq_top_iff a ha g hg).mpr h)
    obtain ⟨hp, hreflection⟩ := rootRankOneFactorization k G hG S i hi a ha g hg hg₁
    obtain ⟨p, hp⟩ := hp.exists
    let n : normalizerPoints i := ⟨p.1 * g * p.2, hp.2.2⟩
    have hna : weylAction i n a = -a :=
      (hreflection p hp).2.2.1.weylAction_apply_self i hi.isSplitSubtorus.1 n
    have h := (mem_rootAnnihilator.mp (hfix n⁻¹)) a ha
    rw [map_sub, eval_normalizer_smul, inv_inv, hna, ← evalAt_apply, map_neg, evalAt_apply] at h
    linarith
  intro x
  rw [htranslate, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hw₀, zero_vadd]

end Uniqueness

section ScalarExtension

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (B : IntegerValuationBuildingData v G)
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G} (s : B.S ⟶ T)
  (ℓ : Type u) [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ] [IsGalois k ℓ]

local notation "b" => algebraBaseMap k ℓ
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "Gℓ" => baseChanged k ℓ G
local notation "tℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t
local notation "sℓ" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s

private instance extendedAffine : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

private instance extendedSmooth [Smooth G.X.hom] : Smooth (Gℓ).X.hom := by
  change Smooth (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

set_option maxHeartbeats 900000 in
private theorem galoisScalarExtension_aux [Mono (tℓ).hom.hom.left]
    (hcomp : CommGroupScheme.groupHom s ≫ t = B.i) (ht : IsMaximalTorus t)
    (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ)))
    (e : ℕ) (he : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e)
    (hσ : ∀ (σ : ℓ ≃ₐ[k] ℓ) (a : ℓˣ),
      IntegerValuation.order vℓ (Units.map σ.toMonoidHom a) = IntegerValuation.order vℓ a)
    (hQ : IsQuasiSplit G) (hπ : ∃ π : kˣ, IntegerValuation.order v π = 1)
    (hT : IsMaximalSplitTorus (T := Tℓ) tℓ)
    (D : KPApartmentData (S := Tℓ) tℓ (IntegerValuation.order vℓ)) :
    (∃! θ : B.ReducedBuilding → D.ReducedBuilding, IsGaloisScalarExtension ℓ vℓ t B s D e θ) ∧
      ∀ θ : B.ReducedBuilding → D.ReducedBuilding,
        IsGaloisScalarExtension ℓ vℓ t B s D e θ → Function.Injective θ := by
  classical
  have hG := B.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have htc : IsClosedSubgroup t := ht.2.1
  have : IsClosedImmersion t.hom.hom.left := htc
  have : Mono t.hom.hom.left := inferInstance
  have : IsAffineHom T.toGrp.X.hom := htc.isAffineHom
  have : LocallyOfFiniteType T.toGrp.X.hom := htc.locallyOfFiniteType
  have : Algebra.IsAlgebraic k ℓ := Algebra.IsAlgebraic.of_finite k ℓ
  have hGℓ : IsConnectedReductive Gℓ := hG.baseChange_of_algebraicExtension (K := ℓ)
  have : LocallyOfFiniteType (Gℓ).X.hom := inferInstance
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hTsplit : IsSplitTorus (Tℓ).toGrp := hT.isSplitSubtorus.1
  have htℓ : IsMaximalTorus (T := Tℓ) tℓ :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq ℓ ht.1 htc
      (maximalTorusCentralizer k G hG T t ht)
  have hroots : (relativeRoots (T := Tℓ) (G := Gℓ) tℓ).Finite :=
    IsSplitTorus.finite_relativeRoots (T := Tℓ) (G := Gℓ) tℓ hTsplit
  have : Finite (relativeRoots (T := Tℓ) (G := Gℓ) tℓ) := hroots.to_subtype
  have hE : RelativeRoot.HasOppositeFactorPairs (T := Tℓ) tℓ :=
    (RelativeRoot.hasRankOneFactorization_iff_hasOppositeFactorPairs (T := Tℓ) tℓ hTsplit).mp
      (rootRankOneFactorization ℓ Gℓ hGℓ Tℓ tℓ hT)
  have hC := isTorus_of_quasiSplit_torusCentralizer quasiSplitTorusCentralizerExistence
    maximalSplitTorusConjugacy hQ B.isMaximalSplitTorus B.centralizer.isRepresentedBy
  have htcent := ht.isRepresentedBy_torusCentralizer_of_isTorus (CommGroupScheme.groupHom s)
    hcomp B.centralizer.j B.centralizer.isRepresentedBy B.centralizer.isClosedSubgroup hC
  have hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) :=
    ((hcomp ▸ B.isMaximalSplitTorus : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ t)).of_comp
      htc).isLargestSplitSubtorus
  have hfactor := baseChange_groupHom_comp_of_factorization (K := ℓ) s hcomp
  -- Undo the ramification factor in the extension's integer normalization.
  have he₀ : e ≠ 0 := by
    rintro rfl
    simpa using he 0
  let c : ℝ := (e : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he₀))
  have hce : c * (e : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr he₀)
  let ω := scaledUnitsOrder vℓ c
  have hωσ (σ : ℓ ≃ₐ[k] ℓ) (a : ℓˣ) : (ω (Units.map σ.toMonoidHom a)).toAdd = (ω a).toAdd := by
    change c * IntegerValuation.order vℓ (Units.map σ.toMonoidHom a) = c * IntegerValuation.order vℓ a
    rw [hσ]
  have hωext (a : kˣ) : (ω (Units.map (algebraMap k ℓ).toMonoidHom a)).toAdd =
      IntegerValuation.order v a := by
    change c * IntegerValuation.order vℓ (Units.map (algebraMap k ℓ).toMonoidHom a) = _
    rw [order_ext v vℓ e he, ← mul_assoc, hce, one_mul]
  obtain ⟨π, hπ₁⟩ := hπ
  have hπ₀ : IntegerValuation.order v π ≠ 0 := hπ₁ ▸ one_ne_zero
  let D₀ := D.rescale c hc
  -- Restrict rescaled fixed points to the supplied base apartment.
  let X := {x : D.Apartment // ∀ σ : ℓ ≃ₐ[k] ℓ,
    RootFunctionFamily.galoisAction k ℓ T G σ x.val = x.val}
  have hrescaleFix (x : X) (σ : ℓ ≃ₐ[k] ℓ) :
      RootFunctionFamily.galoisAction k ℓ T G σ (KPApartmentData.rescalePoint hc x.val).val =
        (KPApartmentData.rescalePoint hc x.val).val := by
    rw [KPApartmentData.rescalePoint_val, ← RootFunctionFamily.rescale_galoisAction, x.property σ]
  let R₀ (x : D.Apartment) : RootFunctionFamily B.S G :=
    torusFieldRestrictedRootFunctionFamily (G := G) (T := Tℓ) (j := tℓ) hS hTsplit hE
      (D₀.isRootDatumValuation_of_mem (KPApartmentData.rescalePoint hc x).mem) sℓ
  have hRmem (x : X) : R₀ x.val ∈ B.apartment.carrier :=
    KPApartmentData.torusFieldRestricted_mem_of_galoisFixed s t v ⟨π, hπ₀⟩ hG B.isMaximalSplitTorus
      hcomp htc htcent hS hTsplit htℓ hE ω hωσ hωext D₀ (KPApartmentData.rescalePoint hc x.val)
      (hrescaleFix x) B.isOmegaCompatible
  let R (x : X) : B.Apartment := ⟨R₀ x.val, hRmem x⟩
  have hRinj : Function.Injective R := by
    intro x y hxy
    apply Subtype.ext
    apply KPApartmentData.rescalePoint_injective hc
    exact D₀.eq_of_torusFieldRestricted_eq B.i hS hs ht.1 hTsplit hE hfactor ω (fun _ => rfl)
      ⟨π, by rwa [hωext]⟩ _ _ (hrescaleFix x) (hrescaleFix y) (congrArg KPApartmentData.Apartment.val hxy)
  let L (w : V B.S) : V Tℓ := (e : ℝ) • descentCocharacterMap k ℓ s hS w
  let vaddX (w : V B.S) (x : X) : X := ⟨(rootAnnihilator tℓ).mkQ (L w) +ᵥ x.val, by
    intro σ
    rw [Submodule.mkQ_apply, KPApartmentData.val_mk_vadd, RootFunctionFamily.galoisAction_vadd,
      x.property σ]
    simp only [L, map_smul, galoisCocharacterAction_descentCocharacterMap]⟩
  have hRvadd (w : V B.S) (x : X) : R (vaddX w x) = (rootAnnihilator B.i).mkQ w +ᵥ R x := by
    apply KPApartmentData.Apartment.ext
    change R₀ ((rootAnnihilator tℓ).mkQ (L w) +ᵥ x.val) = w +ᵥ R₀ x.val
    apply torusFieldRestricted_eq_vadd_of_eq_descent_vadd hS hTsplit hE _ _ w
    simp only [KPApartmentData.rescalePoint_val, Submodule.mkQ_apply, KPApartmentData.val_mk_vadd,
      RootFunctionFamily.rescale_vadd, L, smul_smul, hce, one_smul]
  have hDstable := KPApartmentData.galoisStable_of_isSplitTorus k ℓ t hGℓ hTsplit htℓ
    (order_mul vℓ) hσ D
  obtain ⟨x₀, hx₀⟩ := KPApartmentData.exists_galoisFixed k ℓ t D hDstable
  have hRsurj : Function.Surjective R := by
    intro x
    let z : X := ⟨x₀, hx₀⟩
    obtain ⟨w, hw⟩ := B.apartment.equipollent_of_mem (R z).mem x.mem
    exact ⟨vaddX w z, (hRvadd w z).trans (KPApartmentData.Apartment.ext hw.symm)⟩
  let E := Equiv.ofBijective R ⟨hRinj, hRsurj⟩
  let α (x : B.Apartment) : D.Apartment := (E.symm x).val
  have hRα (x : B.Apartment) : R (E.symm x) = x := E.apply_symm_apply x
  have hαfix (x : B.Apartment) : ∀ σ : ℓ ≃ₐ[k] ℓ,
      RootFunctionFamily.galoisAction k ℓ T G σ (α x).val = (α x).val := (E.symm x).property
  have hαvadd (x : B.Apartment) (w : V B.S) :
      α ((rootAnnihilator B.i).mkQ w +ᵥ x) = (rootAnnihilator tℓ).mkQ (L w) +ᵥ α x := by
    change (E.symm _).val = (vaddX w (E.symm x)).val
    apply congrArg (fun y : X => y.val)
    apply hRinj
    rw [hRα, hRvadd, hRα]
  -- Transport normalizer points and the sharp fixers for the quotient map.
  let nℓ (n : normalizerPoints B.i) : normalizerPoints (T := Tℓ) tℓ :=
    normalizerPointsFieldExtend (K := ℓ) t
      ⟨n.val, mem_normalizerPoints_of_torusCentralizer B.i t htcent n⟩
  let smulX (n : normalizerPoints B.i) (x : X) : X := ⟨nℓ n • x.val, by
    intro σ
    have hn : normalizerGaloisAction k ℓ t σ (nℓ n) = nℓ n :=
      Subtype.ext (rationalConjugate_rationalExtend k ℓ G σ (n : rationalPoints G))
    rw [KPApartmentData.val_smul, RootFunctionFamily.galoisAction_smul, hn, x.property σ]⟩
  have hRsmul (n : normalizerPoints B.i) (x : X) : R (smulX n x) = n • R x := by
    apply KPApartmentData.Apartment.ext
    change R₀ (nℓ n • x.val) = n • R₀ x.val
    dsimp only [R₀]
    rw [KPApartmentData.rescalePoint_smul]
    exact torusFieldRestrictedRootFunctionFamily_normalizer_smul s t hfactor hS hTsplit hE
      (KPApartmentData.rescalePoint hc x.val).isValuation n (nℓ n) rfl
  have hαsmul (n : normalizerPoints B.i) (x : B.Apartment) : α (n • x) = nℓ n • α x := by
    change (E.symm _).val = (smulX n (E.symm x)).val
    apply congrArg (fun y : X => y.val)
    apply hRinj
    rw [hRα, hRsmul, hRα]
  let : MulAction (rationalPoints G) D.ReducedBuilding :=
    MulAction.compHom D.ReducedBuilding (rationalExtend k ℓ G)
  let f : B.Apartment →[normalizerPoints B.i] D.ReducedBuilding :=
    ⟨fun x => D.apartmentMap (α x), fun n x => by
      change D.apartmentMap (α (n • x)) = rationalExtend k ℓ G (n : rationalPoints G) • D.apartmentMap (α x)
      rw [hαsmul, D.apartmentMap_smul]
      rfl⟩
  have hfixer (x : B.Apartment) : B.apartment.sharpFixerFamily x ≤
      MulAction.stabilizer (rationalPoints G) (f x) := by
    change B.apartment.sharpFixer {x} ≤
      (D.reducedFixer (D.apartmentMap (α x))).comap (rationalExtend k ℓ G)
    refine le_trans ?_ (Subgroup.comap_mono (D.sharpFixer_le_reducedFixer (α x)))
    rw [← D.sharpFixer_rescalePoint hc (α x)]
    refine iSup_le fun a => ?_
    rw [B.apartment.rootFixer_singleton]
    exact filtration_le_comap_sharpFixer_of_torusFieldRestriction s hcomp hS hTsplit hE D₀
      (KPApartmentData.rescalePoint hc (α x)) B.apartment x
      (congrArg KPApartmentData.Apartment.val (hRα x).symm) a
  let θ := ApartmentQuotient.lift B.apartment.sharpFixerFamily f hfixer
  have hθap (x : B.Apartment) : θ (B.apartmentMap x) = D.apartmentMap (α x) :=
    ApartmentQuotient.lift_apartment B.apartment.sharpFixerFamily f hfixer x
  have hθ : IsGaloisScalarExtension ℓ vℓ t B s D e θ := by
    refine ⟨hcomp, θ.map_smul, ⟨α, hθap, ?_, hαfix⟩⟩
    simpa only [L, scalarExtensionDirection_eq_descent s hS] using hαvadd
  have hDinj : Function.Injective D.apartmentMap := D.apartmentMap_injective hGℓ hT
  have hαinj : Function.Injective α := fun _ _ h => E.symm.injective (Subtype.ext h)
  have hθinj : Function.Injective θ :=
    ApartmentQuotient.lift_injective B.apartment.sharpFixerFamily f hfixer
      (B.hasCommonApartments ⟨π, hπ₁⟩) (hDinj.comp hαinj)
  -- Compare any other apartment map to the identity through restriction.
  have huniq (ψ : B.ReducedBuilding → D.ReducedBuilding)
      (hψ : IsGaloisScalarExtension ℓ vℓ t B s D e ψ) : ψ = θ := by
    obtain ⟨β, hβap, hβvadd, hβfix⟩ := hψ.apartment
    have hβsmul (n : normalizerPoints B.i) (x : B.Apartment) : β (n • x) = nℓ n • β x := by
      apply hDinj
      rw [← hβap, ← B.normalizer_smul_apartmentMap, hψ.equivariant, hβap, D.apartmentMap_smul]
      rfl
    let βX (x : B.Apartment) : X := ⟨β x, hβfix x⟩
    have hβXvadd (x : B.Apartment) (w : V B.S) :
        βX ((rootAnnihilator B.i).mkQ w +ᵥ x) = vaddX w (βX x) := by
      apply Subtype.ext
      simpa only [scalarExtensionDirection_eq_descent s hS] using hβvadd x w
    have hβXsmul (n : normalizerPoints B.i) (x : B.Apartment) :
        βX (n • x) = smulX n (βX x) := Subtype.ext (hβsmul n x)
    have hbase := apartment_eq_self_of_translation_and_normalizer hG B.isMaximalSplitTorus
      (fun x => R (βX x)) (fun x w => by rw [hβXvadd, hRvadd])
      (fun n x => by rw [hβXsmul, hRsmul])
    have hβα (x : B.Apartment) : β x = α x :=
      congrArg Subtype.val (hRinj ((hbase x).trans (hRα x).symm))
    funext y
    obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap y
    rw [hψ.equivariant, hθ.equivariant, hβap, hθap, hβα]
  exact ⟨⟨θ, hθ, huniq⟩, fun ψ hψ => (huniq ψ hψ).symm ▸ hθinj⟩

end ScalarExtension

/-- The extension-of-scalars embedding of KP 7.9.2 over the maximal unramified field. -/
theorem galoisScalarExtension : GaloisScalarExtensionStatement.{u} := by
  intro F _ _ _ _ G _ B T t s hcomp ht ℓ _ _ _ _ vℓ hvℓ e he hT D
  have := mono_of_isMaximalSplitTorus hT
  exact galoisScalarExtension_aux B s ℓ hcomp ht vℓ e he (order_galois F vℓ hvℓ e he)
    (MaximalUnramified.isQuasiSplit F B.isConnectedReductive)
    (MaximalUnramified.exists_order_eq_one F) hT D

end Langlands.Geometry.Building

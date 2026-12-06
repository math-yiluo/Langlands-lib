import Langlands.Geometry.Building.ChevalleyRelativeOriginFieldExtension
import Langlands.Geometry.Building.SplitGaloisExtension
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor

/-! # Chevalley points of two pinnings over a common splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem torusRestrictedRootDepthSubgroup_eq_of_transport
    {F : Type u} [Field F]
    {S T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {i : U.toGrp ⟶ H} [Mono i.hom.hom.left]
    {j : T.toGrp ⟶ H} [Mono j.hom.hom.left]
    (e : U ≅ T)
    (hi : i ≫ (Iso.refl H).hom = CommGroupScheme.groupHom e.hom ≫ j)
    (f : S ⟶ U) (t : S ⟶ T) (ht : f ≫ e.hom = t)
    {φ : RootFunctionFamily U H} (hφ : IsRootDatumValuation i φ)
    (hψ : IsRootDatumValuation j (RootFunctionFamily.transportEquiv e (Iso.refl H) φ))
    (a : characterLattice S) (r : ℝ) :
    torusRestrictedRootDepthSubgroup hφ f a r =
      torusRestrictedRootDepthSubgroup hψ t a r := by
  let eχ := characterLattice.congr e
  have hroot (χ : characterLattice U) : eχ χ ∈ relativeRoots j ↔ χ ∈ relativeRoots i :=
    roots_mem_of_transport_iff e (Iso.refl H) hi χ
  have hrestrict (χ : characterLattice U) : t ≫ eχ χ = f ≫ χ := by
    change t ≫ e.inv ≫ χ = f ≫ χ
    rw [← ht, Category.assoc, Iso.hom_inv_id_assoc]
  have hlevel (χ : characterLattice U) (d : ℝ) :
      hφ.filtrationSubgroup χ d = hψ.filtrationSubgroup (eχ χ) d := by
    ext g
    change (g ∈ rootFiltration i φ χ d ↔ g ∈ rootFiltration j _ (eχ χ) d)
    simpa only [Iso.refl_hom, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
      (rootFiltration_transport_iff e (Iso.refl H) hi φ χ d g).symm
  unfold torusRestrictedRootDepthSubgroup
  apply le_antisymm
  · refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m =>
      iSup_le fun hm => iSup_le fun heq => ?_
    rw [hlevel]
    exact le_iSup_of_le (eχ χ) (le_iSup_of_le ((hroot χ).2 hχ)
      (le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le ((hrestrict χ).trans heq) le_rfl))))
  · refine iSup_le fun ξ => ?_
    obtain ⟨χ, rfl⟩ := eχ.surjective ξ
    refine iSup_le fun hχ => iSup_le fun m => iSup_le fun hm => iSup_le fun heq => ?_
    rw [← hlevel]
    exact le_iSup_of_le χ (le_iSup_of_le ((hroot χ).1 hχ)
      (le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le ((hrestrict χ).symm.trans heq) le_rfl))))

private theorem galois_fixed_transport_torus
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {T U : CommGroupScheme (Spec (CommRingCat.of k))}
    (e : U ≅ T) (ψ : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (σ : K ≃ₐ[k] K)
    (hψ : RootFunctionFamily.galoisAction k K U G σ ψ = ψ) :
    let ξ := RootFunctionFamily.transportEquiv ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso e)
      (Iso.refl ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)) ψ
    RootFunctionFamily.galoisAction k K T G σ ξ = ξ := by
  have hcomm (a : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)) :=
    characterLattice.galoisRepresentation_naturality k K e.hom σ⁻¹ a
  apply RootFunctionFamily.ext
  intro a g
  simp only [RootFunctionFamily.galoisAction_apply, RootFunctionFamily.transportEquiv_apply,
    characterLattice.congr_symm_apply, Functor.mapIso_hom, Iso.refl_inv,
    rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, ← hcomm]
  exact congrArg (fun φ => φ ((CommGroupScheme.baseChange (algebraBaseMap k K)).map e.hom ≫ a) g) hψ

namespace IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [IsGalois k K] [FiniteDimensional k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P Q : GaloisCompatiblePinningData k K G)
  (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjQ : (torusCentralizer B.i).IsRepresentedBy Q.inclusion)

local notation "b" => algebraBaseMap k K
local notation "G_K" => (GroupScheme.baseChange b).obj G
local notation "T_P" => (CommGroupScheme.baseChange b).obj P.torus
local notation "T_Q" => (CommGroupScheme.baseChange b).obj Q.torus
local notation "j_P" => (GroupScheme.baseChange b).map P.inclusion
local notation "j_Q" => (GroupScheme.baseChange b).map Q.inclusion
local notation "s_P" => (Additive.ofMul (torusCentralizerFactor B.i hjP) : B.S ⟶ P.torus)
local notation "s_Q" => (Additive.ofMul (torusCentralizerFactor B.i hjQ) : B.S ⟶ Q.torus)
local notation "s_PK" => (CommGroupScheme.baseChange b).map s_P
local notation "s_QK" => (CommGroupScheme.baseChange b).map s_Q
local notation "hS" => B.isMaximalSplitTorus.isSplitSubtorus.1
local notation "o_P" => henselianSplitChevalleyOrigin hv hH P
local notation "o_Q" => henselianSplitChevalleyOrigin hv hH Q
local notation "D_P" => henselianChevalleyApartment hv hH P
local notation "D_Q" => henselianChevalleyApartment hv hH Q

/-- The unique comparison of the two representatives of the centralizer. -/
def chevalleyCentralizerIso : Q.torus ≅ P.torus :=
  CommGroupScheme.isoOfGroupIso (hjQ.isoOfIsRepresentedBy hjP)

local notation "e" => B.chevalleyCentralizerIso P Q hjP hjQ
local notation "e_K" => (CommGroupScheme.baseChange b).mapIso e

omit [IsGalois k K] [FiniteDimensional k K] in
theorem chevalleyCentralizerIso_baseChange_comp :
    CommGroupScheme.groupHom (e_K).hom ≫ j_P = j_Q := by
  change (GroupScheme.baseChange b).map (hjQ.isoOfIsRepresentedBy hjP).hom ≫ j_P = _
  rw [← Functor.map_comp, hjQ.isoOfIsRepresentedBy_hom_comp hjP]

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem centralizerIso_baseChange_factor :
    s_QK ≫ (e_K).hom = s_PK := by
  rw [Functor.mapIso_hom, ← Functor.map_comp]
  congr 1
  change torusCentralizerFactor B.i hjQ ≫ (hjQ.isoOfIsRepresentedBy hjP).hom =
    torusCentralizerFactor B.i hjP
  apply hjP.hom_ext
  rw [Category.assoc, hjQ.isoOfIsRepresentedBy_hom_comp hjP, torusCentralizerFactor_comp,
    torusCentralizerFactor_comp]

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem centralizerFactor_baseChange :
    CommGroupScheme.groupHom s_PK ≫ j_P = (GroupScheme.baseChange b).map B.i := by
  change (GroupScheme.baseChange b).map (torusCentralizerFactor B.i hjP) ≫ j_P = _
  rw [← Functor.map_comp, torusCentralizerFactor_comp]

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem centralizerIso_square :
    j_Q ≫ (Iso.refl G_K).hom = CommGroupScheme.groupHom (e_K).hom ≫ j_P :=
  (Category.comp_id _).trans (B.chevalleyCentralizerIso_baseChange_comp P Q hjP hjQ).symm

private local instance firstTorusMono : Mono (j_P).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono

private local instance secondTorusMono : Mono (j_Q).hom.hom.left :=
  Q.isMaximalTorus_baseChange.2.1.mono

local notation "ψ" => RootFunctionFamily.transportEquiv e_K (Iso.refl G_K) (o_Q).val

/-- The split Chevalley origin of the second pinning, in the apartment of the first. -/
def transportedChevalleyOrigin : (D_P).Apartment := by
  let E := (D_Q).transport e_K (Iso.refl G_K) (centralizerIso_square B P Q hjP hjQ)
  let order := fun x : Kˣ => (henselianUnitsOrder v hH K x).toAdd
  have hadd (x y : Kˣ) : order (x * y) = order x + order y := by
    simp only [order, map_mul, toAdd_mul]
  have hE : E = D_P := E.eq_of_isMaximalTorus_of_isSplitTorus
    P.pinning.isConnectedReductive P.isSplitTorus_baseChange P.isMaximalTorus_baseChange hadd D_P
  exact ⟨ψ, hE ▸ (⟨(o_Q).val, (o_Q).mem, rfl⟩ : ψ ∈ E.carrier)⟩

local notation "y" => B.transportedChevalleyOrigin hv hH P Q hjP hjQ

omit [FiniteDimensional k K] in
@[simp]
theorem transportedChevalleyOrigin_val : (y).val = ψ := rfl

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem firstOppositePairs : RelativeRoot.HasOppositeFactorPairs (T := T_P) j_P := by
  have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_P j_P
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
  exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists

variable (hjcP : IsClosedSubgroup P.inclusion) (hjcQ : IsClosedSubgroup Q.inclusion)

local notation "p" => B.chevalleyPoint hv hH P hjP hjcP
local notation "q" => B.chevalleyPoint hv hH Q hjQ hjcQ
local notation "hPair" => firstOppositePairs P

private theorem transportedOrigin_restrictionFiltration [Smooth G.X.hom] (z : B.Apartment)
    (hz : z.val = torusFieldRestrictedRootFunctionFamily hS P.isSplitTorus_baseChange hPair
      (y).isValuation s_PK)
    (a : characterLattice B.S) (ha : a ∈ relativeRoots B.i) (r : ℝ) :
    B.apartment.filtration q a r = B.apartment.filtration z a r := by
  rw [B.chevalleyPoint_filtration hv hH Q hjQ hjcQ a ha r]
  apply SetLike.coe_injective
  change (torusFieldRestrictedRootDepthSubgroup (o_Q).isValuation s_QK a r : Set
    (rationalPoints G)) = rootFiltration B.i z.val a r
  rw [hz, rootFiltration_torusFieldRestrictedRootFunctionFamily B.i hS
    P.isSplitTorus_baseChange hPair (y).isValuation s_PK (centralizerFactor_baseChange B P hjP)
    a ha r]
  have hdepth := torusRestrictedRootDepthSubgroup_eq_of_transport e_K
    (centralizerIso_square B P Q hjP hjQ) s_QK s_PK
    (centralizerIso_baseChange_factor B P Q hjP hjQ) (o_Q).isValuation (y).isValuation
    (characterLattice.baseChange b B.S a) r
  unfold torusFieldRestrictedRootDepthSubgroup
  rw [hdepth]

/-- The two Chevalley points differ by a translation that induces the same
translation of the split origins after transport of the centralizer torus. -/
theorem exists_chevalleyPoint_vadd_transport :
    ∃ w : V B.S, q = (rootAnnihilator B.i).mkQ w +ᵥ p ∧
      ψ = descentCocharacterMap k K s_P hS w +ᵥ (o_P).val := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjcP.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjcP.locallyOfFiniteType
  let : Smooth (G_K).X.hom := P.pinning.isConnectedReductive.smooth
  let : LocallyOfFiniteType (G_K).X.hom := inferInstance
  let : IsAffineHom (G_K).X.hom := inferInstance
  let : Finite (relativeRoots (T := T_P) j_P) :=
    (@IsSplitTorus.finite_relativeRoots K _ T_P G_K ‹IsAffineHom (G_K).X.hom›
      ‹LocallyOfFiniteType (G_K).X.hom› j_P P.isSplitTorus_baseChange).to_subtype
  have ht := IsMaximalSplitTorus.isLargestSplitSubtorus
    (B.isMaximalSplitTorus.isMaximalSplitTorus_torusCentralizerFactor hjP hjcP)
  have hT : IsTorus P.torus.toGrp := ⟨K, inferInstance, inferInstance, P.isSplitTorus_baseChange⟩
  have hy (σ : K ≃ₐ[k] K) : RootFunctionFamily.galoisAction k K P.torus G σ (y).val = (y).val :=
    galois_fixed_transport_torus e (o_Q).val σ (galoisAction_henselianSplitChevalleyOrigin hv hH Q σ)
  obtain ⟨w, hw⟩ := (D_P).exists_descent_vadd_of_galoisFixed hS ht hT o_P y
    (galoisAction_henselianSplitChevalleyOrigin hv hH P) hy
  let z : B.Apartment := (rootAnnihilator B.i).mkQ w +ᵥ p
  have hz : z.val = torusFieldRestrictedRootFunctionFamily hS P.isSplitTorus_baseChange hPair
      (y).isValuation s_PK :=
    (KPApartmentData.val_mk_vadd (D := B.apartment) w p).trans
      (torusFieldRestricted_eq_vadd_of_eq_descent_vadd hS P.isSplitTorus_baseChange hPair
        (o_P).isValuation (y).isValuation w hw).symm
  refine ⟨w, ?_, hw⟩
  apply KPApartmentData.eq_of_filtration_le
  · intro a ha
    exact KPApartmentData.neg_mem_relativeRoots_of_rankOne hS
      (rootRankOneFactorization k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus) q ha
  · intro a ha r
    exact le_of_eq (transportedOrigin_restrictionFiltration hv hH B P Q hjP hjQ hjcQ z hz a ha r)

/-- A specified displacement of relative Chevalley points determines the
displacement of their split origins along the descended cocharacter map. -/
theorem transport_splitChevalleyOrigin_of_chevalleyPoint_eq_vadd (w : V B.S)
    (h : q = (rootAnnihilator B.i).mkQ w +ᵥ p) :
    ψ = descentCocharacterMap k K s_P hS w +ᵥ (o_P).val := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨u, hu, hsplit⟩ := B.exists_chevalleyPoint_vadd_transport hv hH P Q hjP hjQ hjcP hjcQ
  have hq : (rootAnnihilator B.i).mkQ u = (rootAnnihilator B.i).mkQ w :=
    vadd_right_cancel p (hu.symm.trans h)
  have hcomp : CommGroupScheme.groupHom s_P ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hjP
  let d := B.splitReducedDirection (K := K) P.inclusion s_P hcomp P.isSplitTorus_baseChange
  have heq : (rootAnnihilator j_P).mkQ (descentCocharacterMap k K s_P hS u) =
      (rootAnnihilator j_P).mkQ (descentCocharacterMap k K s_P hS w) :=
    (B.splitReducedDirection_mk P.inclusion s_P hcomp P.isSplitTorus_baseChange u).symm.trans
      ((congrArg d hq).trans
        (B.splitReducedDirection_mk P.inclusion s_P hcomp P.isSplitTorus_baseChange w))
  exact hsplit.trans ((KPApartmentData.val_mk_vadd (D := D_P) _ o_P).symm.trans
    ((congrArg (fun v => (v +ᵥ o_P : (D_P).Apartment).val) heq).trans
      (KPApartmentData.val_mk_vadd (D := D_P) _ o_P)))

end IntegerValuationBuildingData

end Langlands.Geometry.Building

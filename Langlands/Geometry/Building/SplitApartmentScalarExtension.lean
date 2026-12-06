import Langlands.Geometry.Building.TameDescent.RamifiedRootFiltration
import Langlands.Geometry.Building.CrossTorusReducedBuilding
import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Scalar extension of an apartment for a split maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.KPApartmentData

private theorem splitTorusCompatible_centralizer {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} {v : Valuation k (WithZero (Multiplicative ℤ))}
    (s : S.toGrp ⟶ S.toGrp) (hs : s = 𝟙 S.toGrp)
    (h : Function.Bijective (Cartan.restrictionEvaluation s))
    {φ : RootFunctionFamily S G} (hφ : IsSplitTorusCompatible i (IntegerValuation.order v) φ) :
    IntegerValuation.IsCentralizerCompatible v i i s h φ := by
  subst s
  intro a ha z u hu
  let χ := (rationalCharacters.equivCharacterLattice S).symm a
  have hχ : Cartan.characterRestriction (𝟙 S.toGrp) χ = a := by
    rw [Cartan.characterRestriction, AddMonoidHom.comp_apply, characterRestrict_id]
    exact (rationalCharacters.equivCharacterLattice S).apply_symm_apply a
  have he := IntegerValuation.eval_centralizerTranslation v (𝟙 S.toGrp) h z χ
  rw [hχ] at he
  rw [he]
  exact hφ a ha z u hu

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {w : Valuation K (WithZero (Multiplicative ℤ))}

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => baseChanged k K G
local notation "i_K" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange b) i : CommGroupScheme.toGrp S_K ⟶ G_K)

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance extendedMono : Mono (i_K).hom.hom.left := by
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  change Mono ((Over.pullback b).map i.hom.hom).left
  infer_instance

set_option maxHeartbeats 850000 in
/-- With a split maximal torus, scalar extension of the apartment is determined by
field restriction of the scaled root values. It induces an equivariant map of
reduced buildings and scales the natural linear direction by the same factor. -/
theorem exists_splitMaximalTorus_scalarExtension
    (hG : IsConnectedReductive G) (hS : IsSplitTorus S.toGrp) (hi : IsMaximalTorus i)
    {c : ℝ} (hc : 0 < c)
    (horder : ∀ t : kˣ,
      IntegerValuation.order w (Units.map (algebraMap k K).toMonoidHom t) =
        c * IntegerValuation.order v t)
    (hnontrivial : ∃ t : kˣ, IntegerValuation.order v t ≠ 0)
    (D : KPApartmentData i (IntegerValuation.order v))
    (E : @KPApartmentData K _ S_K G_K i_K extendedMono extendedAffine
      (IntegerValuation.order w)) :
    ∃ (e : D.Apartment → E.Apartment) (f : D.ReducedBuilding → E.ReducedBuilding),
      (∀ x, RootFunctionFamily.fieldRestrict (k := k) (e x).val = x.val.rescale c) ∧
      (∀ x, f (D.apartmentMap x) = E.apartmentMap (e x)) ∧
      (∀ g z, f (g • z) = rationalExtend k K G g • f z) ∧
      (∀ (x : D.Apartment) (z : V S),
        e ((rootAnnihilator i).mkQ z +ᵥ x) =
          (rootAnnihilator i_K).mkQ ((splitCocharacterBaseChange (K := K) S hS) (c • z))
            +ᵥ e x) ∧
      Function.Injective (fun y : E.Apartment => RootFunctionFamily.fieldRestrict (k := k) y.val) := by
  let hsplit := hi.isMaximalSplitTorus hS
  have hself := maximalTorusCentralizer k G hG S i hi
  have hrep : (torusCentralizer i).IsRepresentedBy i :=
    ⟨Over.mono_of_mono_left _, hself.symm⟩
  have hclosed : IsClosedSubgroup i := hi.2.1
  have hfactor : 𝟙 S.toGrp ≫ i = i := Category.id_comp _
  let C : CentralizerDatum i :=
    ⟨S.toGrp, i, 𝟙 S.toGrp, hclosed, hrep, hfactor,
      Cartan.restrictionEvaluation_id_bijective hS⟩
  have hC : IntegerValuation.IsOmegaCompatible v D C :=
    fun φ hφ => splitTorusCompatible_centralizer C.s rfl C.bijective
      (D.isSplitTorusCompatible_of_mem hφ)
  let sK : (S_K).toGrp ⟶ (S_K).toGrp := (GroupScheme.baseChange b).map (𝟙 S.toGrp)
  have hsK : sK = 𝟙 (S_K).toGrp := (GroupScheme.baseChange b).map_id _
  have hbij : Function.Bijective (Cartan.restrictionEvaluation (S := S_K) sK) := by
    rw [hsK]
    exact Cartan.restrictionEvaluation_id_bijective (hS.baseChange b)
  have hEC (ψ : RootFunctionFamily S_K G_K) (hψ : ψ ∈ E.carrier) :
      @IntegerValuation.IsCentralizerCompatible K _ S_K G_K (S_K).toGrp
        w i_K extendedAffine i_K sK hbij ψ :=
    @splitTorusCompatible_centralizer K _ S_K G_K extendedAffine i_K w
      sK hsK hbij ψ (E.isSplitTorusCompatible_of_mem hψ)
  obtain ⟨e, f, he, _, hf, hsmul, hinj⟩ := @IntegerValuation.exists_mulDepth_apartment_comparison
    k K _ _ _ S G _ _ i _ hG hsplit v w c hc horder hnontrivial C D hC E hbij hEC
  refine ⟨e, f, he, hf, hsmul, fun x z => ?_, hinj⟩
  apply hinj
  change RootFunctionFamily.fieldRestrict (k := k) (e ((rootAnnihilator i).mkQ z +ᵥ x)).val =
    RootFunctionFamily.fieldRestrict (k := k)
      ((rootAnnihilator i_K).mkQ (splitCocharacterBaseChange (K := K) S hS (c • z)) +ᵥ e x).val
  rw [he]
  change (z +ᵥ x.val).rescale c = RootFunctionFamily.fieldRestrict (k := k)
    (splitCocharacterBaseChange (K := K) S hS (c • z) +ᵥ (e x).val)
  rw [RootFunctionFamily.rescale_vadd, RootFunctionFamily.fieldRestrict_vadd hS, he]

section Transport

variable {T : CommGroupScheme (Spec (CommRingCat.of K))}
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {j : T.toGrp ⟶ H} [Mono j.hom.hom.left]

set_option maxHeartbeats 650000 in
/-- Present split scalar extension in any isomorphic upper group and torus.
The rational-point map and restriction are specified through the comparison
isomorphisms. -/
theorem exists_splitMaximalTorus_scalarExtension_transport
    (t : T ≅ S_K) (p : G_K ≅ H)
    (hsq : j ≫ p.inv = CommGroupScheme.groupHom t.hom ≫ i_K)
    (hG : IsConnectedReductive G) (hS : IsSplitTorus S.toGrp) (hi : IsMaximalTorus i)
    {c : ℝ} (hc : 0 < c)
    (horder : ∀ z : kˣ,
      IntegerValuation.order w (Units.map (algebraMap k K).toMonoidHom z) =
        c * IntegerValuation.order v z)
    (hnontrivial : ∃ z : kˣ, IntegerValuation.order v z ≠ 0)
    (D : KPApartmentData i (IntegerValuation.order v))
    (A : KPApartmentData j (IntegerValuation.order w))
    (extendPoint : rationalPoints G → rationalPoints H)
    (hpoint : ∀ g, rationalPoints.map p.hom (rationalExtend k K G g) = extendPoint g)
    (restrict : RootFunctionFamily T H → RootFunctionFamily S G)
    (hres : ∀ ψ, restrict ψ = RootFunctionFamily.fieldRestrict (k := k)
      (RootFunctionFamily.transportEquiv t p.symm ψ)) :
    ∃ (α : D.Apartment → A.Apartment) (f : D.ReducedBuilding → A.ReducedBuilding),
      (∀ x, restrict (α x).val = (x.val).rescale c) ∧
      (∀ x, f (D.apartmentMap x) = A.apartmentMap (α x)) ∧
      (∀ g x, f (g • x) = extendPoint g • f x) ∧
      (∀ (x : D.Apartment) (z : V S),
        α ((rootAnnihilator i).mkQ z +ᵥ x) =
          (rootAnnihilator j).mkQ ((cocharacterRealCongr t).symm
            ((splitCocharacterBaseChange (K := K) S hS) (c • z))) +ᵥ α x) ∧
      Function.Injective (fun y : A.Apartment => restrict y.val) := by
  let A' := A.transport t p.symm hsq
  let a := A.apartmentTransportEquiv t p.symm hsq
  let m := A.reducedBuildingTransportEquiv t p.symm hsq
  obtain ⟨α, f, hα, hf, hequiv, hdir, hinj⟩ :=
    exists_splitMaximalTorus_scalarExtension hG hS hi hc horder hnontrivial D A'
  have hr (x : A.Apartment) : restrict x.val = RootFunctionFamily.fieldRestrict (k := k) (a x).val :=
    hres x.val
  refine ⟨a.symm ∘ α, m.symm ∘ f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change restrict (a.symm (α x)).val = x.val.rescale c
    rw [hr, Equiv.apply_symm_apply]
    exact hα x
  · intro x
    apply m.injective
    change m (m.symm (f (D.apartmentMap x))) = m (A.apartmentMap (a.symm (α x)))
    rw [Equiv.apply_symm_apply, A.reducedBuildingTransportEquiv_apartmentMap,
      Equiv.apply_symm_apply, hf]
  · intro g x
    apply m.injective
    change m (m.symm (f (g • x))) = m (extendPoint g • m.symm (f x))
    have hpoint' : rationalPoints.map p.symm.hom (extendPoint g) = rationalExtend k K G g := by
      rw [← hpoint g]
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.symm_hom,
        Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
    rw [Equiv.apply_symm_apply, A.reducedBuildingTransportEquiv_smul, Equiv.apply_symm_apply,
      hequiv, hpoint']
  · intro x z
    apply a.injective
    change a (a.symm (α ((rootAnnihilator i).mkQ z +ᵥ x))) =
      a ((rootAnnihilator j).mkQ ((cocharacterRealCongr t).symm
        ((splitCocharacterBaseChange (K := K) S hS) (c • z))) +ᵥ a.symm (α x))
    rw [Equiv.apply_symm_apply, A.apartmentTransportEquiv_vadd, Equiv.apply_symm_apply, hdir]
    change _ = (rootAnnihilator i_K).mkQ (cocharacterRealCongr t ((cocharacterRealCongr t).symm
      ((splitCocharacterBaseChange (K := K) S hS) (c • z)))) +ᵥ α x
    rw [LinearEquiv.apply_symm_apply]
  · intro x y hxy
    apply a.injective
    apply hinj
    exact (hr x).symm.trans (hxy.trans (hr y))

end Transport

end Langlands.Geometry.Building.KPApartmentData

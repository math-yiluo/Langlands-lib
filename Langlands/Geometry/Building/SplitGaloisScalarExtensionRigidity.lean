import Langlands.Geometry.Building.SplitGaloisExtension
import Langlands.Geometry.Building.Admissible.IsomorphismProof
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives

/-! # Rigidity of equivariant scalar extension to a split apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [IsGalois k E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
  [LocallyOfFiniteType T.toGrp.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (j : T.toGrp ⟶ G) (s : B.S ⟶ T)

local notation "T_E" => CategoryTheory.Functor.obj
  (CommGroupScheme.baseChange (algebraBaseMap k E)) T
local notation "G_E" => baseChanged k E G
local notation "j_E" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k E)) j :
    CommGroupScheme.toGrp T_E ⟶ G_E)

private instance rigidityBaseChangeAffine : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k E))
  infer_instance

set_option maxHeartbeats 600000 in
/-- Two equivariant maps with the same normalized directions and Galois-fixed chart images
into a split apartment agree. The Galois splitting extension may be infinite. -/
theorem eq_of_galoisFixed_scalarExtension [hm : Mono (j_E).hom.hom.left]
    [Finite (relativeRoots (T := T_E) j_E)]
    (hfactor : CommGroupScheme.groupHom s ≫ j = B.i)
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hT : IsTorus T.toGrp) (hTE : IsSplitTorus (T_E).toGrp)
    {ω : Eˣ → ℝ} (D : @KPApartmentData E _ T_E G_E j_E hm
      (rigidityBaseChangeAffine (G := G) (E := E)) ω)
    (hGE : IsConnectedReductive G_E) (hmax : IsMaximalSplitTorus (T := T_E) j_E)
    {c : ℝ} (hc : 0 < c)
    {f g : B.ReducedBuilding → D.ReducedBuilding}
    (hf : ∀ (p : rationalPoints G) x, f (p • x) = rationalExtend k E G p • f x)
    (hg : ∀ (p : rationalPoints G) x, g (p • x) = rationalExtend k E G p • g x)
    (α β : B.Apartment → D.Apartment)
    (hα : ∀ x, f (B.apartmentMap x) = D.apartmentMap (α x))
    (hβ : ∀ x, g (B.apartmentMap x) = D.apartmentMap (β x))
    (hαvadd : ∀ (x : B.Apartment) (w : V B.S),
      α ((rootAnnihilator B.i).mkQ w +ᵥ x) =
        (rootAnnihilator j_E).mkQ (c • scalarExtensionDirection E s w) +ᵥ α x)
    (hβvadd : ∀ (x : B.Apartment) (w : V B.S),
      β ((rootAnnihilator B.i).mkQ w +ᵥ x) =
        (rootAnnihilator j_E).mkQ (c • scalarExtensionDirection E s w) +ᵥ β x)
    (hαfix : ∀ (x : B.Apartment) (σ : E ≃ₐ[k] E),
      RootFunctionFamily.galoisAction k E T G σ (α x).val = (α x).val)
    (hβfix : ∀ (x : B.Apartment) (σ : E ≃ₐ[k] E),
      RootFunctionFamily.galoisAction k E T G σ (β x).val = (β x).val) :
    f = g := by
  let o : B.Apartment := Classical.choice inferInstance
  let A := B.splitApartmentExtension j s hfactor hTE D o (α o) c
  have hαA (x : B.Apartment) : α x = A x := by
    obtain ⟨w, hw⟩ := KPApartmentData.exists_mk_vadd_eq o x
    change x = (rootAnnihilator B.i).mkQ w +ᵥ o at hw
    rw [hw, hαvadd]
    symm
    simpa only [splitApartmentExtension_origin, A] using
      B.splitApartmentExtension_mk_vadd j s hfactor hTE D o (α o) c o w
  have hrange := B.range_splitApartmentExtension j s hfactor hTE D o (α o) c
    (hαfix o) hs hT hc
  have hb : β o ∈ Set.range A := by
    change β o ∈ Set.range (B.splitApartmentExtension j s hfactor hTE D o (α o) c)
    rw [hrange]
    exact hβfix o
  obtain ⟨y, hy⟩ := hb
  have hy : α y = β o := (hαA y).trans hy
  let d : TranslationSpace B.i := y -ᵥ o
  have hy' : y = d +ᵥ o := (vsub_vadd y o).symm
  have hβshift (x : B.Apartment) : β x = α (d +ᵥ x) := by
    obtain ⟨w, hw⟩ := KPApartmentData.exists_mk_vadd_eq o x
    change x = (rootAnnihilator B.i).mkQ w +ᵥ o at hw
    rw [hw, hβvadd, ← hy, vadd_comm d, ← hy']
    exact (hαvadd y w).symm
  have hd (n : normalizerPoints B.i) : translationAction B.i n d = d := by
    have hβn : β (n • o) = α (n • y) := by
      apply D.apartmentMap_injective hGE hmax
      calc
        D.apartmentMap (β (n • o)) = g (B.apartmentMap (n • o)) := (hβ _).symm
        _ = rationalExtend k E G n • g (B.apartmentMap o) := by
          rw [← B.normalizer_smul_apartmentMap, hg]
        _ = rationalExtend k E G n • f (B.apartmentMap y) := by rw [hβ, hα, hy]
        _ = f (B.apartmentMap (n • y)) := by
          rw [← B.normalizer_smul_apartmentMap, hf]
        _ = D.apartmentMap (α (n • y)) := hα _
    rw [hβshift, hy', KPApartmentData.smul_vadd, hαA, hαA] at hβn
    have heq := B.splitApartmentExtension_injective j s hfactor hTE D o (α o) c hc hβn
    exact (vadd_right_cancel (n • o) heq).symm
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let R := RelativeRootReflectionData.ofOppositeFactorPairs B.i
    B.isMaximalSplitTorus.isSplitSubtorus.1 B.hasOppositeFactorPairs
  have hd0 : d = 0 := eq_zero_of_forall_translationAction_eq R hd
  funext z
  obtain ⟨p, x, rfl⟩ := B.exists_smul_apartmentMap z
  rw [hf, hg, hα, hβ, hβshift, hd0, zero_vadd]

set_option maxHeartbeats 450000 in
/-- Two instances of the scalar-extension predicate in the same split apartment
agree for a positive normalization factor. -/
theorem eq_of_isGaloisScalarExtension [hm : Mono (j_E).hom.hom.left]
    [Finite (relativeRoots (T := T_E) j_E)]
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hTE : IsSplitTorus (T_E).toGrp)
    {w : Valuation E (WithZero (Multiplicative ℤ))}
    (D : @KPApartmentData E _ T_E G_E j_E hm
      (rigidityBaseChangeAffine (G := G) (E := E)) (IntegerValuation.order w))
    (hGE : IsConnectedReductive G_E) (hmax : IsMaximalTorus (T := T_E) j_E)
    {c : ℕ} (hc : 0 < c)
    {f g : B.ReducedBuilding → D.ReducedBuilding}
    (hf : @IsGaloisScalarExtension k _ E _ _ v w G _ T j hm B s D c f)
    (hg : @IsGaloisScalarExtension k _ E _ _ v w G _ T j hm B s D c g) :
    f = g := by
  have hT : IsTorus T.toGrp := IsTorus.of_baseChange (K := E) (T := T.toGrp) hTE.isTorus
  obtain ⟨α, hα, hαvadd, hαfix⟩ := hf.apartment
  obtain ⟨β, hβ, hβvadd, hβfix⟩ := hg.apartment
  exact B.eq_of_galoisFixed_scalarExtension j s hf.comp_eq hs hT hTE D hGE
    (hmax.isMaximalSplitTorus hTE) (Nat.cast_pos.mpr hc) hf.equivariant hg.equivariant
    α β hα hβ hαvadd hβvadd hαfix hβfix

end Langlands.Geometry.Building.IntegerValuationBuildingData

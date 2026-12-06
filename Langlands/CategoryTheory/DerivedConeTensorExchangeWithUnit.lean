import Langlands.CategoryTheory.DerivedConeTensorExchange

/-!
# Tensor comparisons of derived cone triangles and exchanges via computation units
-/

noncomputable section

universe v u v' u' v₂ u₂ v₃ u₃

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

open DerivedCone

section Algebra

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]

omit [MonoidalCategory 𝒟] in
/-- Cancel an inverse: from `x ≫ d = y ≫ c ≫ mi` and `mi ≫ m = 𝟙`, `x ≫ d ≫ m = y ≫ c`. -/
theorem comp_comp_eq_of_eq_comp_inv {P₀ P₁ P₂ P₃ P₄ : 𝒟} {x : P₀ ⟶ P₁} {d : P₁ ⟶ P₂}
    {m : P₂ ⟶ P₃} {mi : P₃ ⟶ P₂} {y : P₀ ⟶ P₄} {c : P₄ ⟶ P₃} (h : x ≫ d = y ≫ c ≫ mi)
    (hm : mi ≫ m = 𝟙 P₃) : x ≫ d ≫ m = y ≫ c := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, hm, Category.comp_id]

/-- Bookkeeping for `coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃_kFlat`. -/
theorem coneUnit_tensor_paste {A₀ A₁ B B' Tk Ti ZK ZI YK YI : 𝒟}
    {cuK : A₀ ⟶ Tk} {cuI : A₁ ⟶ Ti} {fI : Ti ⟶ A₁} {qc : A₀ ⟶ A₁} {tρ : Tk ⟶ Ti}
    {eA : B ⟶ B'} {dK : Tk ⊗ B ⟶ ZK} {dI : Ti ⊗ B ⟶ ZI} {tρP : ZK ⟶ ZI}
    {chK : A₀ ⊗ B' ⟶ YK} {chI : A₁ ⊗ B' ⟶ YI} {tρP' : YK ⟶ YI} {μK : YK ⟶ ZK} {μI : YI ⟶ ZI}
    (hm : Mono tρP)
    (hnat : tρ ▷ B ≫ dI = dK ≫ tρP) (hu : qc ≫ cuI = cuK ≫ tρ)
    (hd : dI = Ti ◁ eA ≫ fI ▷ B' ≫ chI ≫ μI) (hcf : cuI ≫ fI = 𝟙 A₁)
    (hch : qc ▷ B' ≫ chI = chK ≫ tρP') (hμ : tρP' ≫ μI = μK ≫ tρP) :
    cuK ▷ B ≫ dK = A₀ ◁ eA ≫ chK ≫ μK := by
  have := hm
  refine (cancel_mono tρP).1 ?_
  have h₁ : cuK ▷ B ≫ tρ ▷ B = qc ▷ B ≫ cuI ▷ B := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hu]
  have h₂ : cuI ▷ B ≫ Ti ◁ eA ≫ fI ▷ B' = A₁ ◁ eA := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, hcf, id_whiskerRight, Category.comp_id]
  calc (cuK ▷ B ≫ dK) ≫ tρP = cuK ▷ B ≫ tρ ▷ B ≫ dI := by
        rw [Category.assoc, ← hnat]
    _ = qc ▷ B ≫ (cuI ▷ B ≫ Ti ◁ eA ≫ fI ▷ B') ≫ chI ≫ μI := by
        rw [← Category.assoc, h₁, hd]; simp only [Category.assoc]
    _ = (A₀ ◁ eA ≫ chK ≫ μK) ≫ tρP := by
        rw [h₂, ← whisker_exchange_assoc, reassoc_of% hch, hμ]; simp only [Category.assoc]

/-- Bookkeeping for `coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃`. -/
theorem coneUnit_tensor_resolution_paste {A₀ Tk BF BP CF CP ZF ZP YF YP : 𝒟}
    {cuK : A₀ ⟶ Tk} {lπ : BF ⟶ BP} {dF : Tk ⊗ BF ⟶ ZF} {dP : Tk ⊗ BP ⟶ ZP}
    {tπ : ZF ⟶ ZP} {μF : ZF ⟶ YF} {μP : ZP ⟶ YP} {tπ' : YF ⟶ YP}
    {αF : BF ⟶ CF} {αP : BP ⟶ CP} {qπ : CF ⟶ CP} {chF : A₀ ⊗ CF ⟶ YF} {chP : A₀ ⊗ CP ⟶ YP}
    (he : Epi (A₀ ◁ lπ))
    (hF : cuK ▷ BF ≫ dF ≫ μF = A₀ ◁ αF ≫ chF) (hnat : Tk ◁ lπ ≫ dP = dF ≫ tπ)
    (hμ : tπ ≫ μP = μF ≫ tπ') (hch : A₀ ◁ qπ ≫ chP = chF ≫ tπ') (hα : lπ ≫ αP = αF ≫ qπ) :
    cuK ▷ BP ≫ dP ≫ μP = A₀ ◁ αP ≫ chP := by
  have := he
  refine (cancel_epi (A₀ ◁ lπ)).1 ?_
  calc A₀ ◁ lπ ≫ cuK ▷ BP ≫ dP ≫ μP = cuK ▷ BF ≫ (Tk ◁ lπ ≫ dP) ≫ μP := by
        rw [whisker_exchange_assoc]; simp only [Category.assoc]
    _ = (cuK ▷ BF ≫ dF ≫ μF) ≫ tπ' := by
        rw [hnat]; simp only [Category.assoc]; rw [hμ]
    _ = A₀ ◁ lπ ≫ A₀ ◁ αP ≫ chP := by
        rw [hF, Category.assoc, ← hch, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, hα]

/-- Bookkeeping for the target side of `derivedConeTensorHom_exchangeWithUnit_hom₃_kInjective_kFlat`. -/
theorem exchange_rhs_unit_aux
    {A₀ A₀' A₀'' A₁ A₂ A₃ B₀ B₀' B₀'' B₁ B₂ B₃ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ V W₁ W₂ W₃ W₄ : 𝒟}
    {ex₀ : A₀ ⟶ A₁} {ee : B₀ ⟶ B₁} {dd' : A₁ ⊗ B₁ ⟶ Z₁} {tμ : Z₁ ⟶ Z₂}
    {z₁ : Z₂ ⟶ Z₅} {z₂ : Z₅ ⟶ Z₆}
    {tγγ : Z₁ ⟶ Z₃} {tμQ : Z₃ ⟶ Z₄} {tQμ : Z₄ ⟶ Z₆}
    {tγ₃ : A₁ ⟶ A₂} {Λγ : B₁ ⟶ B₂} {dd'' : A₂ ⊗ B₂ ⟶ Z₃}
    {cu₀ : A₃ ⟶ A₂} {αP : B₂ ⟶ B₃} {ch' : A₃ ⊗ B₃ ⟶ Z₄}
    {μQ'' : A₃ ⊗ B₃ ⟶ W₁} {qi' : W₁ ⟶ W₂} {qc' : W₂ ⟶ W₃}
    {cu'' : W₃ ⟶ Z₄} {qcμ : W₃ ⟶ W₄} {cu' : W₄ ⟶ Z₆}
    {Lcu : A₀' ⟶ A₀} {Lfac : A₀ ⟶ A₀'} {γc : A₀' ⟶ A₀''} {qmI : A₀'' ⟶ A₃}
    {Le : B₀ ⟶ B₀'} {γFP : B₀' ⟶ B₀''} {qa : B₀'' ⟶ B₃}
    {μQ' : A₀'' ⊗ B₀'' ⟶ V} {qma : V ⟶ W₁} {qall : V ⟶ W₄}
    (hi : tμ ≫ z₁ ≫ z₂ = tγγ ≫ tμQ ≫ tQμ)
    (hii : dd' ≫ tγγ = (tγ₃ ⊗ₘ Λγ) ≫ dd'')
    (hC1 : cu₀ ▷ B₂ ≫ dd'' ≫ tμQ = A₃ ◁ αP ≫ ch')
    (hch : ch' = μQ'' ≫ qi' ≫ qc' ≫ cu'')
    (hvi : cu'' ≫ tQμ = qcμ ≫ cu')
    (hcu : Lcu ≫ ex₀ ≫ tγ₃ = γc ≫ qmI ≫ cu₀) (hfc : Lfac ≫ Lcu = 𝟙 A₀)
    (hviii : ee ≫ Λγ ≫ αP = Le ≫ γFP ≫ qa)
    (hix : (qmI ⊗ₘ qa) ≫ μQ'' = μQ' ≫ qma)
    (hx : qma ≫ qi' ≫ qc' ≫ qcμ = qall) :
    ((ex₀ ⊗ₘ ee) ≫ dd' ≫ tμ) ≫ z₁ ≫ z₂ = (Lfac ⊗ₘ Le) ≫ (γc ⊗ₘ γFP) ≫ μQ' ≫ qall ≫ cu' := by
  have hvii : ex₀ ≫ tγ₃ = Lfac ≫ γc ≫ qmI ≫ cu₀ := by
    rw [← hcu, ← Category.assoc, hfc, Category.id_comp]
  have hC1' : (cu₀ ⊗ₘ 𝟙 B₂) ≫ dd'' ≫ tμQ = (𝟙 A₃ ⊗ₘ αP) ≫ ch' := by
    rw [tensorHom_id, id_tensorHom]
    exact hC1
  have h₁ : (ex₀ ⊗ₘ ee) ≫ (tγ₃ ⊗ₘ Λγ) =
      ((Lfac ≫ γc ≫ qmI) ⊗ₘ (ee ≫ Λγ)) ≫ (cu₀ ⊗ₘ 𝟙 B₂) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hvii, Category.comp_id]
    simp only [Category.assoc]
  have h₂ : ((Lfac ≫ γc ≫ qmI) ⊗ₘ (ee ≫ Λγ)) ≫ (𝟙 A₃ ⊗ₘ αP) =
      (Lfac ⊗ₘ Le) ≫ (γc ⊗ₘ γFP) ≫ (qmI ⊗ₘ qa) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.assoc, hviii]
  have hw : (ex₀ ⊗ₘ ee) ≫ (tγ₃ ⊗ₘ Λγ) ≫ dd'' ≫ tμQ =
      (Lfac ⊗ₘ Le) ≫ (γc ⊗ₘ γFP) ≫ (qmI ⊗ₘ qa) ≫ ch' := by
    rw [reassoc_of% h₁, hC1', reassoc_of% h₂]
  have hv : ch' ≫ tQμ = μQ'' ≫ qi' ≫ qc' ≫ qcμ ≫ cu' := by
    rw [hch]
    simp only [Category.assoc]
    rw [hvi]
  rw [Category.assoc, Category.assoc, hi, reassoc_of% hii, reassoc_of% hw, hv, reassoc_of% hix,
    reassoc_of% hx]

end Algebra

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_derivedConeTensorExchangeWithUnit_C :
    HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensorExchangeWithUnit_D :
    HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

variable [HasDerivedCategory.{v} C] [HasDerivedCategory.{v'} D]
  [Abelian.HasFunctorialFlatResolution C] [Abelian.HasFunctorialFlatResolution D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G} (tt : ChainTensorData τ)
  (Λ : DerivedCategory C ⥤ DerivedCategory D)
  (α : Q ⋙ Λ ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q)

section Unit

/-- **The tensor comparison on arbitrary complexes, K-flat case.** For an arbitrary complex `K` and a
K-flat complex `P`, the computation unit at `K` followed by the tensor comparison
`derivedConeTensorHom` is `chainConeTensorHom` followed by the inverse tensorator of `Q`. -/
theorem coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃_kFlat (K : CochainComplex C ℤ)
    (P : CochainComplex.KFlat C) :
    (coneUnitApp τ K).hom₃ ▷ Λ.obj (Q.obj P.obj) ≫
        (((derivedConeTensorHom tt Λ (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α)).app
          (Q.obj K)).app (Q.obj P.obj)).hom₃ =
      (Q.mapTriangle.obj ((mappingConeTriangleFunctor τ).obj K)).obj₃ ◁
          eApp Λ (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α) P ≫
        (chainConeTensorHom tt K P.obj).hom₃ ≫
        ((derivedConeTriangle τ).map (μIsoKFlat K P).inv).hom₃ := by
  let e := Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α
  let ρ := (CochainComplex.toKInjectiveResolution.{v} C).app K
  have : QuasiIso ρ := (CochainComplex.monoQuasiIso_toKInjectiveResolution_app.{v} C K).2
  let I : CochainComplex.KInjectives C :=
    CochainComplex.KInjectives.mk ((CochainComplex.kInjectiveResolutionFunctor.{v} C).obj K)
  have : I.obj.IsKInjective := I.property
  have hρ : IsIso (Q.map ρ) := inferInstance
  have hmono : Mono (Triangle.π₃.map (((targetBifunctor τ).map (Q.map ρ)).app (Q.obj P.obj))) :=
    inferInstance
  have hnat := map_app_app_naturality_left (derivedConeTensorHom tt Λ e) Triangle.π₃ (Q.map ρ)
    (Q.obj P.obj)
  have hu := congrArg TriangleMorphism.hom₃ (coneUnitApp_naturality τ ρ)
  simp only [Pretriangulated.comp_hom₃] at hu
  have hd := (congrArg TriangleMorphism.hom₃ (derivedConeTensorHom_app_app tt Λ e I P)).trans
    (dChainApp_hom₃ tt Λ e I P)
  have hcf : (coneUnitApp τ I.obj).hom₃ ≫ (facApp τ I).hom₃ = 𝟙 _ := by
    rw [← Pretriangulated.comp_hom₃]
    unfold coneUnitApp facApp
    rw [derivedConeTriangleUnit_app_of_isKInjective]
    exact congrArg TriangleMorphism.hom₃ ((derivedConeTriangleFac τ).inv_hom_id_app _)
  have hch := congrArg TriangleMorphism.hom₃ (chainConeTensorHom_naturality_left tt ρ P.obj)
  simp only [Pretriangulated.comp_hom₃] at hch
  have hμ := congrArg (fun x => ((derivedConeTriangle τ).map x).hom₃)
    (μIsoKFlat_inv_naturality_left ρ P)
  simp only [Functor.map_comp, Pretriangulated.comp_hom₃] at hμ
  exact coneUnit_tensor_paste hmono hnat hu hd hcf hch hμ

/-- **The tensor comparison on arbitrary complexes.** For arbitrary complexes `K` and `P`, the
computation unit at `K` followed by the tensor comparison `derivedConeTensorHom` and the tensorator
of `Q` is `chainConeTensorHom` after the comparison `α` at `P`. -/
theorem coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃ (K P : CochainComplex C ℤ) :
    (coneUnitApp τ K).hom₃ ▷ Λ.obj (Q.obj P) ≫
        (((derivedConeTensorHom tt Λ (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α)).app
          (Q.obj K)).app (Q.obj P)).hom₃ ≫
        ((derivedConeTriangle τ).map (Functor.LaxMonoidal.μ Q K P)).hom₃ =
      (Q.mapTriangle.obj ((mappingConeTriangleFunctor τ).obj K)).obj₃ ◁ α.hom.app P ≫
        (chainConeTensorHom tt K P).hom₃ := by
  let e := Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α
  have hres : (HomologicalComplex.quasiIso C (.up ℤ)).localizerMorphismKFlat.HasLeftResolutions :=
    inferInstance
  let R := (hres P).some
  let Fl : CochainComplex.KFlat C := R.X₁
  let π : Fl.obj ⟶ P := R.w
  have : QuasiIso π := by
    have h := R.hw
    rwa [HomologicalComplex.mem_quasiIso_iff] at h
  have : IsIso (Q.map π) := inferInstance
  have hepi : Epi ((Q.mapTriangle.obj ((mappingConeTriangleFunctor τ).obj K)).obj₃ ◁
      Λ.map (Q.map π)) := inferInstance
  have hF₀ := coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃_kFlat tt Λ α K Fl
  have hF : (coneUnitApp τ K).hom₃ ▷ Λ.obj (Q.obj Fl.obj) ≫
        (((derivedConeTensorHom tt Λ e).app (Q.obj K)).app (Q.obj Fl.obj)).hom₃ ≫
        ((derivedConeTriangle τ).map (Functor.LaxMonoidal.μ Q K Fl.obj)).hom₃ =
      (Q.mapTriangle.obj ((mappingConeTriangleFunctor τ).obj K)).obj₃ ◁ α.hom.app Fl.obj ≫
        (chainConeTensorHom tt K Fl.obj).hom₃ := by
    have hinv : ((derivedConeTriangle τ).map (μIsoKFlat K Fl).inv).hom₃ ≫
        ((derivedConeTriangle τ).map (Functor.LaxMonoidal.μ Q K Fl.obj)).hom₃ = 𝟙 _ :=
      ((derivedConeTriangle τ ⋙ Triangle.π₃).mapIso (μIsoKFlat K Fl)).inv_hom_id
    exact comp_comp_eq_of_eq_comp_inv hF₀ hinv
  have hnat := map_app_app_naturality_right (derivedConeTensorHom tt Λ e) Triangle.π₃ (Q.obj K)
    (Q.map π)
  have hμ := congrArg (fun x => ((derivedConeTriangle τ).map x).hom₃)
    (Functor.LaxMonoidal.μ_natural_right Q K π)
  simp only [Functor.map_comp, Pretriangulated.comp_hom₃] at hμ
  have hch := congrArg TriangleMorphism.hom₃ (chainConeTensorHom_naturality_right tt K π)
  simp only [Pretriangulated.comp_hom₃] at hch
  have hα := α.hom.naturality π
  exact coneUnit_tensor_resolution_paste hepi hF hnat hμ hch hα

end Unit

section Exchange

variable {C' : Type u₂} [Category.{v₂} C'] [Abelian C'] [IsGrothendieckAbelian.{v₂} C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalClosed C'] [BraidedCategory C']
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [IsGrothendieckAbelian.{v₃} D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D']

local instance hasColimitsOfSize_derivedConeTensorExchangeWithUnit_C' :
    HasColimitsOfSize.{0, 0} C' :=
  hasColimitsOfSizeShrink C'

local instance hasColimitsOfSize_derivedConeTensorExchangeWithUnit_D' :
    HasColimitsOfSize.{0, 0} D' :=
  hasColimitsOfSizeShrink D'

variable [HasDerivedCategory.{v₂} C'] [HasDerivedCategory.{v₃} D']
  [Abelian.HasFunctorialFlatResolution C'] [Abelian.HasFunctorialFlatResolution D']
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] {τ' : F' ⟶ G'} (tt' : ChainTensorData τ')
  (Λ' : DerivedCategory C' ⥤ DerivedCategory D')
  (α' : Q ⋙ Λ' ≅ F'.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : Functor.whiskerRight τ s ≫ b = a ≫ Functor.whiskerLeft t τ')
  {Lt : DerivedCategory C ⥤ DerivedCategory C'}
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
  {Ls : DerivedCategory D ⥤ DerivedCategory D'} [Ls.CommShift ℤ]
  (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q) [NatTrans.CommShift γs.hom ℤ]
  [(s.mapHomologicalComplex (.up ℤ)).LaxMonoidal] [(t.mapHomologicalComplex (.up ℤ)).LaxMonoidal]
  [Ls.LaxMonoidal] [Lt.LaxMonoidal]
  (e_ex : Λ ⋙ Ls ⟶ Lt ⋙ Λ')
  (hcone : ∀ K P : CochainComplex C ℤ,
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
          (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K))
          ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (s.mapHomologicalComplex (.up ℤ)).map
          ((CochainComplex.mapBifunctorMappingCone₁Iso
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
              ((F.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor D)).hom ≫
            CochainComplex.mappingCone.map _ _ (tt.a K P) (tt.b K P) (tt.comm K P)) ≫
        ((mappingConeTriangleExchange τ τ' t s a b comm).app (K ⊗ P)).hom₃ =
      (((mappingConeTriangleExchange τ τ' t s a b comm).app K).hom₃ ⊗ₘ
          (NatTrans.mapHomologicalComplex a (.up ℤ)).app P) ≫
        (CochainComplex.mapBifunctorMappingCone₁Iso
            ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).app
              ((t.mapHomologicalComplex (.up ℤ)).obj K))
            ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P))
            (curriedTensor D')).hom ≫
        CochainComplex.mappingCone.map _ _
          (tt'.a ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (tt'.b ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (tt'.comm ((t.mapHomologicalComplex (.up ℤ)).obj K)
            ((t.mapHomologicalComplex (.up ℤ)).obj P)) ≫
        CochainComplex.mappingCone.map _ _
          ((F'.mapHomologicalComplex (.up ℤ)).map
            (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
          ((G'.mapHomologicalComplex (.up ℤ)).map
            (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
          ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).naturality _).symm)
  (hμs : ∀ A B : CochainComplex D ℤ,
      Functor.LaxMonoidal.μ Ls (Q.obj A) (Q.obj B) ≫ Ls.map (Functor.LaxMonoidal.μ Q A B) ≫
          γs.hom.app (A ⊗ B) =
        (γs.hom.app A ⊗ₘ γs.hom.app B) ≫
          Functor.LaxMonoidal.μ Q ((s.mapHomologicalComplex (.up ℤ)).obj A)
            ((s.mapHomologicalComplex (.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) A B))
  (hμt : ∀ A B : CochainComplex C ℤ,
      Functor.LaxMonoidal.μ Lt (Q.obj A) (Q.obj B) ≫ Lt.map (Functor.LaxMonoidal.μ Q A B) ≫
          γt.hom.app (A ⊗ B) =
        (γt.hom.app A ⊗ₘ γt.hom.app B) ≫
          Functor.LaxMonoidal.μ Q ((t.mapHomologicalComplex (.up ℤ)).obj A)
            ((t.mapHomologicalComplex (.up ℤ)).obj B) ≫
          Q.map (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) A B))
  (he : ∀ P : CochainComplex C ℤ,
      e_ex.app (Q.obj P) ≫ Λ'.map (γt.hom.app P) ≫
          α'.hom.app ((t.mapHomologicalComplex (.up ℤ)).obj P) =
        Ls.map (α.hom.app P) ≫ γs.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
          Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app P))

include hcone hμs hμt he in
set_option maxHeartbeats 1000000 in
/-- The exchange via computation units of the tensor comparisons at the images of a K-injective
complex `I` and a K-flat complex `P`. -/
theorem derivedConeTensorHom_exchangeWithUnit_hom₃_kInjective_kFlat
    (I : CochainComplex.KInjectives C) (P : CochainComplex.KFlat C) :
    Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃
          (Λ.obj (Q.obj P.obj)) ≫
        Ls.map (((derivedConeTensorHom tt Λ
          (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α)).app (Q.obj I.obj)).app
            (Q.obj P.obj)).hom₃ ≫
        ((derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs).app
          (Q.obj I.obj ⊗ Q.obj P.obj)).hom₃ =
      (((derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs).app (Q.obj I.obj)).hom₃ ⊗ₘ
          e_ex.app (Q.obj P.obj)) ≫
        (((derivedConeTensorHom tt' Λ'
          (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C') α')).app (Lt.obj (Q.obj I.obj))).app
          (Lt.obj (Q.obj P.obj))).hom₃ ≫
        ((derivedConeTriangle τ').map
          (Functor.LaxMonoidal.μ Lt (Q.obj I.obj) (Q.obj P.obj))).hom₃ := by
  let e := Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α
  let e' := Functor.isoWhiskerLeft (CochainComplex.ιKFlat C') α'
  have : I.obj.IsKInjective := I.property
  have := isIso_μ_of_kFlat_right I.obj P.obj P.property
  have h₁ : IsIso ((derivedConeTriangle τ').map
      (Lt.map (Functor.LaxMonoidal.μ Q I.obj P.obj))).hom₃ :=
    Functor.map_isIso (derivedConeTriangle τ' ⋙ Triangle.π₃) _
  have h₂ : IsIso ((derivedConeTriangle τ').map (γt.hom.app (I.obj ⊗ P.obj))).hom₃ :=
    Functor.map_isIso (derivedConeTriangle τ' ⋙ Triangle.π₃) _
  refine (cancel_mono (((derivedConeTriangle τ').map
      (Lt.map (Functor.LaxMonoidal.μ Q I.obj P.obj))).hom₃ ≫
    ((derivedConeTriangle τ').map (γt.hom.app (I.obj ⊗ P.obj))).hom₃)).1 ?_
  -- the source side
  have hdd := (congrArg TriangleMorphism.hom₃ (derivedConeTensorHom_app_app tt Λ e I P)).trans
    ((dChainApp_hom₃ tt Λ e I P).trans
      (congrArg (fun x => _ ≫ _ ≫ x ≫ _) (chainConeTensorHom_hom₃ tt I.obj P.obj)))
  have hc := hom₃_naturality (derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs)
    (μIsoKFlat I.obj P).inv
  have hd : ((Lt ⋙ derivedConeTriangle τ').map (μIsoKFlat I.obj P).inv).hom₃ ≫
      ((derivedConeTriangle τ').map (Lt.map (Functor.LaxMonoidal.μ Q I.obj P.obj))).hom₃ =
        𝟙 _ :=
    ((Lt ⋙ derivedConeTriangle τ' ⋙ Triangle.π₃).mapIso (μIsoKFlat I.obj P)).inv_hom_id
  have hu := congrArg TriangleMorphism.hom₃
    (derivedConeTriangleExchangeWithUnit_comp_unit_app τ τ' t s a b comm γt γs (I.obj ⊗ P.obj))
  simp only [Pretriangulated.comp_hom₃, localizedConeTriangleExchange_hom₃, Category.assoc] at hu
  have hf := γs.hom.naturality ((CochainComplex.mapBifunctorMappingCone₁Iso
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj)
      ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) (curriedTensor D)).hom ≫
    CochainComplex.mappingCone.map _ _ (tt.a I.obj P.obj) (tt.b I.obj P.obj) (tt.comm I.obj P.obj))
  rw [Functor.comp_map, Functor.comp_map, Q.map_comp, Ls.map_comp, Category.assoc] at hf
  have hg : Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃
        (Λ.obj (Q.obj P.obj)) ≫
      Ls.map (((derivedConeTriangle τ).obj (Q.obj I.obj)).obj₃ ◁ eApp Λ e P) ≫
      Ls.map ((facApp τ I).hom₃ ▷ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)) =
        (Ls.map (facApp τ I).hom₃ ⊗ₘ Ls.map (eApp Λ e P)) ≫
          Functor.LaxMonoidal.μ Ls
            (Q.obj (CochainComplex.mappingCone
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj)))
            (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)) :=
    μ_map_whisker_aux Ls (facApp τ I).hom₃ (eApp Λ e P)
  have hh := hμs (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app I.obj))
    ((F.mapHomologicalComplex (.up ℤ)).obj P.obj)
  have hL := exchange_lhs_aux Ls hdd hc hd hu hf hg hh (map_comp₃_eq Q _ _ _)
  -- the target side
  have hi := congrArg (derivedConeTriangle τ' ⋙ Triangle.π₃).map (hμt I.obj P.obj)
  simp only [Functor.map_comp] at hi
  have hii := sourceBifunctor_hom₃_naturality Λ' (derivedConeTensorHom tt' Λ' e')
    (γt.hom.app I.obj) (γt.hom.app P.obj)
  have hC1 := coneUnitApp_whiskerRight_derivedConeTensorHom_hom₃ tt' Λ' α'
    ((t.mapHomologicalComplex (.up ℤ)).obj I.obj) ((t.mapHomologicalComplex (.up ℤ)).obj P.obj)
  have hch := chainConeTensorHom_hom₃ tt' ((t.mapHomologicalComplex (.up ℤ)).obj I.obj)
    ((t.mapHomologicalComplex (.up ℤ)).obj P.obj)
  have hvi := congrArg TriangleMorphism.hom₃
    (coneUnitApp_naturality τ' (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) I.obj P.obj))
  simp only [Pretriangulated.comp_hom₃] at hvi
  have hcu := congrArg TriangleMorphism.hom₃
    (derivedConeTriangleExchangeWithUnit_comp_unit_app τ τ' t s a b comm γt γs I.obj)
  simp only [Pretriangulated.comp_hom₃, localizedConeTriangleExchange_hom₃, Category.assoc] at hcu
  have hfc₀ : (facApp τ I).hom₃ ≫ (coneUnitApp τ I.obj).hom₃ = 𝟙 _ := by
    rw [← Pretriangulated.comp_hom₃]
    unfold coneUnitApp facApp
    rw [derivedConeTriangleUnit_app_of_isKInjective]
    exact congrArg TriangleMorphism.hom₃ ((derivedConeTriangleFac τ).hom_inv_id_app _)
  have hfc : Ls.map (facApp τ I).hom₃ ≫ Ls.map (coneUnitApp τ I.obj).hom₃ = 𝟙 _ := by
    rw [← Ls.map_comp, hfc₀, Ls.map_id]
  have hix := Functor.LaxMonoidal.μ_natural Q
    ((mappingConeTriangleExchange τ τ' t s a b comm).app I.obj).hom₃
    ((NatTrans.mapHomologicalComplex a (.up ℤ)).app P.obj)
  have hR := exchange_rhs_unit_aux hi hii hC1 hch hvi.symm hcu hfc (he P.obj) hix
    ((map_comp₄_eq Q _ _ _ _).trans (congrArg Q.map (hcone I.obj P.obj)).symm)
  exact hL.trans hR.symm

include hcone hμs hμt he in
/-- **Exchange of the tensor comparisons of derived cone triangles via computation units.** On
third vertices, `μ_Ls ≫ Ls(d(X, Y)) ≫ ex(X ⊗ Y) = (ex(X) ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y) ≫ T'(μ_Lt X Y)`,
where `d`, `d'` are the tensor comparisons `derivedConeTensorHom` and `ex` is the exchange
`DerivedCone.derivedConeTriangleExchangeWithUnit`. Neither `t` nor `s` needs to preserve K-injective
or K-flat complexes. -/
theorem derivedConeTensorHom_exchangeWithUnit_hom₃ (X Y : DerivedCategory C) :
    Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj X).obj₃ (Λ.obj Y) ≫
        Ls.map (((derivedConeTensorHom tt Λ
          (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α)).app X).app Y).hom₃ ≫
        ((derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs).app (X ⊗ Y)).hom₃ =
      (((derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs).app X).hom₃ ⊗ₘ
          e_ex.app Y) ≫
        (((derivedConeTensorHom tt' Λ'
          (Functor.isoWhiskerLeft (CochainComplex.ιKFlat C') α')).app (Lt.obj X)).app
            (Lt.obj Y)).hom₃ ≫
        ((derivedConeTriangle τ').map (Functor.LaxMonoidal.μ Lt X Y)).hom₃ := by
  let e := Functor.isoWhiskerLeft (CochainComplex.ιKFlat C) α
  let e' := Functor.isoWhiskerLeft (CochainComplex.ιKFlat C') α'
  let ex := derivedConeTriangleExchangeWithUnit τ τ' t s a b comm γt γs
  have := Localization.essSurj (CochainComplex.KInjectives.ι ⋙ Q)
    (CochainComplex.KInjectives.quasiIso C)
  have : (CochainComplex.ιKFlat C ⋙ Q).IsLocalization
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).WKFlat :=
    inferInstanceAs (((HomologicalComplex.quasiIso C
      (ComplexShape.up ℤ)).localizerMorphismKFlat.functor ⋙ Q).IsLocalization _)
  have := Localization.essSurj (CochainComplex.ιKFlat C ⋙ Q)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).WKFlat
  refine eq_of_naturality₂ (CochainComplex.KInjectives.ι ⋙ Q) (CochainComplex.ιKFlat C ⋙ Q)
    (S := (derivedConeTriangle τ ⋙ Triangle.π₃ ⋙ Ls) ⋙ curriedTensor (DerivedCategory D') ⋙
      (Functor.whiskeringLeft _ _ _).obj (Λ ⋙ Ls))
    (T := curriedTensor (DerivedCategory C) ⋙
      (Functor.whiskeringRight _ _ _).obj (Lt ⋙ derivedConeTriangle τ' ⋙ Triangle.π₃))
    (fun X Y => Functor.LaxMonoidal.μ Ls ((derivedConeTriangle τ).obj X).obj₃ (Λ.obj Y) ≫
        Ls.map (((derivedConeTensorHom tt Λ e).app X).app Y).hom₃ ≫ (ex.app (X ⊗ Y)).hom₃)
    (fun X Y => ((ex.app X).hom₃ ⊗ₘ e_ex.app Y) ≫
        (((derivedConeTensorHom tt' Λ' e').app (Lt.obj X)).app (Lt.obj Y)).hom₃ ≫
        ((derivedConeTriangle τ').map (Functor.LaxMonoidal.μ Lt X Y)).hom₃)
    (fun f Y => ?_) (fun X _ _ g => ?_) (fun f Y => ?_) (fun X _ _ g => ?_)
    (fun I P => derivedConeTensorHom_exchangeWithUnit_hom₃_kInjective_kFlat tt Λ α tt' Λ' α' t s a
      b comm γt γs e_ex hcone hμs hμt he I P) X Y
  · exact Langlands.DerivedCone.paste₃ (Functor.LaxMonoidal.μ_natural_left Ls _ _)
      (map_app_app_naturality_left (derivedConeTensorHom tt Λ e) (Triangle.π₃ ⋙ Ls) f Y)
      (hom₃_naturality ex (f ▷ Y))
  · exact Langlands.DerivedCone.paste₃ (Functor.LaxMonoidal.μ_natural_right Ls _ _)
      (map_app_app_naturality_right (derivedConeTensorHom tt Λ e) (Triangle.π₃ ⋙ Ls) X g)
      (hom₃_naturality ex (X ◁ g))
  · exact Langlands.DerivedCone.paste₃ (whiskerRight_tensorHom_aux (hom₃_naturality ex f))
      (map_app_app_naturality_left (derivedConeTensorHom tt' Λ' e') Triangle.π₃ (Lt.map f)
        (Lt.obj Y))
      (map_comp_eq_of_eq (derivedConeTriangle τ' ⋙ Triangle.π₃)
        (Functor.LaxMonoidal.μ_natural_left Lt f Y))
  · exact Langlands.DerivedCone.paste₃ (whiskerLeft_tensorHom_aux (e_ex.naturality g))
      (map_app_app_naturality_right (derivedConeTensorHom tt' Λ' e') Triangle.π₃ (Lt.obj X)
        (Lt.map g))
      (map_comp_eq_of_eq (derivedConeTriangle τ' ⋙ Triangle.π₃)
        (Functor.LaxMonoidal.μ_natural_right Lt X g))

end Exchange

end Langlands.DerivedTensorCone

import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalTuple
import Langlands.Shimura.PEL.HarrisTaylorCMFieldLieCotangent
import Langlands.Shimura.PEL.HodgeDeterminantCharpoly

/-! # Prime-local Lie determinants and dimensions over a field -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField TopologicalSpace
open Langlands.AbelianScheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.KottwitzPointCount
open HarrisTaylorCMWeilLevel CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]
local notation "S" => Spec (CommRingCat.of k)
set_option quotPrecheck false
local notation "v" => (Over.mk (𝟙 _) : Over (⊤ : (S).Opens))

variable (a : PrimeLocalIntegers p →+* Γ((Spec (CommRingCat.of k)), ⊤)) (B : AbelianScheme (Spec (CommRingCat.of k)))
  {R : Type} [Ring R] (i : R →+* EndP p B)

/-- The order action on field-valued Lie sections of a prime-local tuple. -/
def fieldLieActionP : R →+* Module.End k (FieldLie k B) where
  toFun x :=
    { toFun := liePSectionOrderAction p a B i v x
      map_add' := map_add _
      map_smul' c w := by
        let g : Module.End Γ(S, ⊤) Γ(B.Lie, ⊤) := liePSectionOrderAction p a B i v x
        let w' : Γ(B.Lie, ⊤) := w
        exact map_smul g ((Scheme.ΓSpecIso (.of k)).inv.hom c) w' }
  map_zero' := LinearMap.ext fun w =>
    LinearMap.congr_fun (map_zero (liePSectionOrderAction p a B i v)) w
  map_one' := LinearMap.ext fun w =>
    LinearMap.congr_fun (map_one (liePSectionOrderAction p a B i v)) w
  map_add' x y := LinearMap.ext fun w =>
    LinearMap.congr_fun (map_add (liePSectionOrderAction p a B i v) x y) w
  map_mul' x y := LinearMap.ext fun w =>
    LinearMap.congr_fun (map_mul (liePSectionOrderAction p a B i v) x y) w

theorem fieldLieActionP_apply (x : R) (w : FieldLie k B) :
    fieldLieActionP a B i x w = (lieMapP p a (i x).asHom).app ⊤ w := rfl

private def fieldBasis {J : Type} [Fintype J]
    (e : SheafOfModules.free (R := (S).ringCatSheaf.over ⊤) J ≅ B.Lie.over ⊤) :
    Module.Basis J k (FieldLie k B) := by
  let : Module k Γ(B.Lie, ⊤) := inferInstanceAs (Module k (FieldLie k B))
  let σ : Γ(S, ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have hσ (c : Γ(S, ⊤)) (w : Γ(B.Lie, ⊤)) : σ c • w = c • w := by
    change σ.symm (σ c) • w = c • w
    rw [RingEquiv.symm_apply_apply]
  let b : Module.Basis J Γ(S, ⊤) Γ(B.Lie, ⊤) := localSectionBasis e v
  exact b.mapCoeffs σ hσ

theorem fieldLie_finrank (d : ℕ) (h : IsLocallyFreeOfRank B.Lie d) :
    Module.finrank k (FieldLie k B) = d := by
  obtain ⟨Q,hQ,hcard⟩ := h
  let : Q.IsLocallyFreeData := hQ
  let x := IsLocalRing.closedPoint k
  have hcov : (⨆ i, Q.X i) = ⊤ := (_root_.Opens.coversTop_iff _ _).mp Q.coversTop
  obtain ⟨t, ht⟩ := Opens.mem_iSup.mp (hcov ▸ (show x ∈ (⊤ : (S).Opens) from trivial))
  have htop : Q.X t = ⊤ := by
    apply top_unique
    intro y _
    exact (IsLocalRing.specializes_closedPoint y).mem_open (Q.X t).isOpen ht
  let J := (Q.generators t).I
  let e : SheafOfModules.free (R := (S).ringCatSheaf.over ⊤) J ≅ B.Lie.over ⊤ :=
    htop ▸ asIso (Q.generators t).π
  let : Fintype J := Fintype.ofEquiv _ (hcard t).some.symm
  rw [Module.finrank_eq_card_basis (fieldBasis B e), Fintype.card_congr (hcard t).some,
    Fintype.card_fin]

private theorem polynomial_fieldBasis {J : Type} [Fintype J] [DecidableEq J]
    (e : SheafOfModules.free (R := (S).ringCatSheaf.over ⊤) J ≅ B.Lie.over ⊤)
    {I : Type} [Fintype I] (u : I → R) :
    MvPolynomial.map (Scheme.ΓSpecIso (.of k)).hom.hom (liePSectionDeterminant p a B i e u v) =
      HodgeDeterminant.polynomial (fieldBasis B e) (fun t => fieldLieActionP a B i (u t)) := by
  let b : Module.Basis J Γ(S, ⊤) Γ(B.Lie, ⊤) := localSectionBasis e v
  rw [liePSectionDeterminant_eq_basis p a B i e u v b]
  let g : I → Module.End Γ(S, ⊤) Γ(B.Lie, ⊤) := fun t => liePSectionOrderAction p a B i v (u t)
  refine HodgeDeterminant.map_polynomial_of_toMatrix (Scheme.ΓSpecIso (.of k)).hom.hom b
    (fieldBasis B e) g (fun t => fieldLieActionP a B i (u t)) ?_
  intro t j l
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hb : (fieldBasis B e) l = (show FieldLie k B from b l) := by
    let : Module k Γ(B.Lie, ⊤) := inferInstanceAs (Module k (FieldLie k B))
    let σ : Γ(S, ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    have hσ (c : Γ(S, ⊤)) (w : Γ(B.Lie, ⊤)) : σ c • w = c • w := by
      change σ.symm (σ c) • w = c • w
      rw [RingEquiv.symm_apply_apply]
    exact Module.Basis.mapCoeffs_apply b σ hσ l
  rw [hb]
  rfl

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (f : PrimeLocalRingOfIntegers K p →+* k)

/-- The sheaf determinant condition on a field point gives the determinant of
arbitrary field-linear combinations of the actions of the order basis. -/
theorem fieldLieActionP_det (α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B)
    (h : Dat.DeterminantCondition (Spec.map (CommRingCat.ofHom f)) B α)
    (z : Fin Dat.rank → k) :
    LinearMap.det (∑ t, z t • fieldLieActionP (baseScalars (Spec.map (CommRingCat.ofHom f))) B
      α.toRingHom (Dat.basis t)) = MvPolynomial.eval z (MvPolynomial.map f Dat.determinant) := by
  classical
  obtain ⟨J, _, ⟨e⟩⟩ := exists_fieldLieChart k B
  let g := CommRingCat.ofHom f
  have hs : secHom (Spec.map g) ⊤ = g ≫ (Scheme.ΓSpecIso (.of k)).inv := by
    calc
      _ = (Scheme.ΓSpecIso _).inv ≫ (Spec.map g).appTop :=
        congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) ((Spec.map g).appLE_eq_app (U := ⊤))
      _ = _ := (Scheme.ΓSpecIso_inv_naturality g).symm
  have hc : (Scheme.ΓSpecIso (.of k)).hom.hom.comp (secHom (Spec.map g) ⊤).hom = f := by
    rw [hs]
    ext x
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id (f x)
  have he := polynomial_fieldBasis (baseScalars (Spec.map g)) B α.toRingHom e (fun t => Dat.basis t)
  rw [h ⊤ J e v, sectionDeterminant] at he
  change MvPolynomial.map (Scheme.ΓSpecIso (.of k)).hom.hom (MvPolynomial.map (secHom (Spec.map g) ⊤).hom
    Dat.determinant) = _ at he
  rw [MvPolynomial.map_map, hc] at he
  rw [he, HodgeDeterminant.eval_polynomial]

end Langlands.Shimura.PEL.KottwitzPointCount

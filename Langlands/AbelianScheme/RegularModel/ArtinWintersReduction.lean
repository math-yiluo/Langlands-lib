import Langlands.AbelianScheme.MinimalRegularModelSemistableOfPicardTorsionStatement
import Langlands.AbelianScheme.RegularModel.ClosedFibreGenusBoundsStatement
import Langlands.AbelianScheme.RegularModel.CurvePicardGeometricEqualityStatement
import Langlands.AbelianScheme.RegularModel.NumericalTypeEntryBoundStatement
import Langlands.AbelianScheme.RegularModel.NumericalTypePicardGraphBoundStatement
import Langlands.AbelianScheme.RegularModel.PicardTorsionSequenceStatement
import Langlands.AbelianScheme.RegularModel.GeometricClosedFibreNodes
import Langlands.AbelianScheme.RegularModel.SemistableClosedFibreProof
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension

/-! # The Artin–Winters numerical and geometric reduction -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

private theorem finrank_le_of_exact_of_injections
    {F V A B D W : Type*} [Field F]
    [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup W]
    [Module F V] [Module F A] [Module F B] [Module F D] [Module F W]
    [Module.Finite F V] [Module.Finite F D] [Module.Finite F W]
    (j : V →ₗ[F] B) (f : A →ₗ[F] B) (g : B →ₗ[F] D) (s : A →ₗ[F] W)
    (hj : Function.Injective j) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hs : Function.Injective s) :
    Module.finrank F V ≤ Module.finrank F W + Module.finrank F D := by
  let gV := g.comp j
  let jK : LinearMap.ker gV →ₗ[F] LinearMap.range f :=
    (j.comp (LinearMap.ker gV).subtype).codRestrict (LinearMap.range f) fun v ↦ by
      rw [← hfg.linearMap_ker_eq]
      exact v.2
  have hjK : Function.Injective jK := by
    intro a b hab
    apply Subtype.ext
    apply hj
    exact congrArg Subtype.val hab
  let liftK := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp jK
  have hlift : Function.Injective liftK :=
    (LinearEquiv.ofInjective f hf).symm.injective.comp hjK
  have hk := LinearMap.finrank_le_finrank_of_injective
    (f := s.comp liftK) (hs.comp hlift)
  have hr := Submodule.finrank_le (LinearMap.range gV)
  have hv := gV.finrank_range_add_finrank_ker
  omega

private theorem intCast_zmod_ne_zero_of_pos_of_lt {n : ℕ} {a : ℤ}
    (ha : 0 < a) (hlt : a < (n : ℤ)) : (a : ZMod n) ≠ 0 := by
  intro haz
  exact (not_le_of_gt hlt) (Int.le_of_dvd ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp haz))

/-- The Artin–Winters reduction: the numerical entry and rank bounds, the numerical type
of the closed fibre, the Picard torsion sequence and its specialization, the closed-fibre
genus bounds and the Picard torsion bound with its equality case imply semistability of
minimal regular models with full Picard torsion. The two genus inequalities are sharp
because the Picard rank lost in the numerical group is at most the graph cycle rank. The
geometric closed fibre is then nodal. -/
theorem regularModelArtinWintersReduction
    (hEntry : NumericalTypeEntryBoundStatement)
    (hGraph : NumericalTypePicardGraphBoundStatement)
    (hData : RegularModelNumericalDataStatement.{u})
    (hExact : RegularModelPicardTorsionSequenceStatement.{u})
    (hSpecial : RegularModelPicardTorsionSpecializationStatement.{u})
    (hGenus : RegularModelClosedFibreGenusBoundsStatement.{u})
    (hBound : CurvePicardTorsionBoundStatement.{u})
    (hSharp : CurvePicardGeometricEqualityStatement.{u}) :
    MinimalRegularModelSemistableOfPicardTorsionStatement.{u} := by
  intro R K _ _ _ _ _ _ C c ℓ hc hg hprime hℓres hlt hpoint ⟨φ, hφ⟩ X x i hmin
  classical
  let : Fact ℓ.Prime := ⟨hprime⟩
  let : IsProper x := hmin.1.2.1
  obtain ⟨D, hTg, hTmin, hTpoint⟩ := hData R K c x i hc hmin.1
  obtain ⟨j, hjm, _⟩ := hTpoint hpoint
  obtain ⟨hmBound, haBound⟩ :=
    hEntry D.type c.genus hg (hTmin hmin) hTg fun _ ↦ hTpoint hpoint
  have hlt' : 768 * (c.genus : ℤ) < (ℓ : ℤ) := by exact_mod_cast hlt
  have hmℓ (j : Fin D.type.n) : (D.type.multiplicity j : ZMod ℓ) ≠ 0 :=
    intCast_zmod_ne_zero_of_pos_of_lt (D.type.multiplicity_pos j)
      ((hmBound j).trans_lt hlt')
  have haℓ (a b : Fin D.type.n) (_ : a ≠ b) (hab : 0 < D.type.intersection a b) :
      (D.type.intersection a b : ZMod ℓ) ≠ 0 := by
    have ha := haBound a b
    rw [abs_of_pos hab] at ha
    exact intCast_zmod_ne_zero_of_pos_of_lt hab (ha.trans_lt hlt')
  obtain ⟨hTfinite, hTrank⟩ := hGraph D.type ℓ hmℓ haℓ
  obtain ⟨degree, _, hrestrict, hexact⟩ := hExact R K c x i hc hmin.1 D ⟨j, hjm⟩ ℓ hprime.pos
  let k := IsLocalRing.ResidueField R
  let Y := modelClosedFibre x
  let p := modelClosedFibreHom x
  let Z := Y.nilradical.subscheme
  let r := Y.nilradical.subschemeι ≫ p
  let : IsProper r := inferInstanceAs (IsProper (Y.nilradical.subschemeι ≫ p))
  let : Z.Over (Spec (.of k)) := ⟨r⟩
  obtain ⟨hYdim, hZdim, hconn, hhg, htqh, hEquality⟩ :=
    hGenus R K c x i hc hmin.1 hpoint D hTg (hTmin hmin)
  obtain ⟨hZfinite, hZrank, _⟩ := hBound k Z r ℓ hZdim.le hℓres
  let TC := AddSubgroup.torsionBy (Additive C.Pic) (ℓ : ℤ)
  let TX := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
  let TT := AddSubgroup.torsionBy D.type.Pic (ℓ : ℤ)
  let TZ := AddSubgroup.torsionBy (Additive Z.Pic) (ℓ : ℤ)
  let : Module (ZMod ℓ) TC := AddSubgroup.torsionBy.zmodModule
  let : Module (ZMod ℓ) TX := AddSubgroup.torsionBy.zmodModule
  let : Module (ZMod ℓ) TT := AddSubgroup.torsionBy.zmodModule
  let : Module (ZMod ℓ) TZ := AddSubgroup.torsionBy.zmodModule
  let : Module.Finite (ZMod ℓ) TT := hTfinite
  let : Module.Finite (ZMod ℓ) TZ := hZfinite
  let V := Fin (2 * c.genus) → ZMod ℓ
  let addφ : V →+ Additive C.Pic := φ.toAdditiveRight
  let φV : V →+ TC := addφ.codRestrict TC fun v ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
    have hv : ℓ • v = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
    change ℓ • addφ v = 0
    rw [← map_nsmul, hv, map_zero])
  have hφV : Function.Injective φV := by
    intro a b hab
    exact Multiplicative.ofAdd.injective (hφ (congrArg (fun t : TC ↦ t.val.toMul) hab))
  let f : TX →ₗ[ZMod ℓ] TC := (mapAddTorsion ℓ (Scheme.Pic.mapHom i).toAdditive).toZModLinearMap ℓ
  let g : TC →ₗ[ZMod ℓ] TT := (mapAddTorsion ℓ degree).toZModLinearMap ℓ
  have hf : Function.Injective f := hrestrict
  have hfg : Function.Exact f g := hexact
  let rZ := Scheme.Pic.mapHom (Y.nilradical.subschemeι ≫ modelClosedFibreι x)
  let s : TX →ₗ[ZMod ℓ] TZ := (mapAddTorsion ℓ rZ.toAdditive).toZModLinearMap ℓ
  have hs : Function.Injective s := by
    have hinj : Set.InjOn rZ {L : X.Pic | L ^ ℓ = 1} :=
      hSpecial R K c x i hc hmin.1 ℓ hℓres
    intro a b hab
    apply Subtype.ext
    change a.val.toMul = b.val.toMul
    have hmem (v : TX) : v.val.toMul ∈ {L : X.Pic | L ^ ℓ = 1} := by
      change v.val.toMul ^ ℓ = 1
      change (ℓ • v.val) = 0
      exact AddSubgroup.torsionBy.nsmul_iff.mp v.2
    exact hinj (hmem a) (hmem b) (congrArg (fun t : TZ ↦ t.val.toMul) hab)
  have hdim := finrank_le_of_exact_of_injections (φV.toZModLinearMap ℓ) f g s
    hφV hf hfg hs
  have hlow : 2 * c.genus ≤ Module.finrank (ZMod ℓ) TZ + D.type.topologicalGenus := by
    change Module.finrank (ZMod ℓ) (Fin (2 * c.genus) → ZMod ℓ) ≤ _ at hdim
    rw [Module.finrank_fin_fun] at hdim
    exact hdim.trans (Nat.add_le_add_left hTrank _)
  let h := Scheme.arithmeticGenus k Z
  let q := curveGeometricGenus r
  change D.type.topologicalGenus + q ≤ h at htqh
  change h ≤ c.genus at hhg
  change Module.finrank (ZMod ℓ) TZ ≤ h + q at hZrank
  have hh : h = c.genus := by omega
  have htq : D.type.topologicalGenus + q = h := by omega
  have hsharp : h + q ≤ Module.finrank (ZMod ℓ) TZ := by omega
  obtain ⟨hred, hsm⟩ := hEquality hh htq
  have hpts := hSharp k Y p ℓ hYdim hred hconn hℓres hsharp
  let b := Spec.algebraMap k (AlgebraicClosure k)
  let Ybar : Scheme := pullback p b
  let a := pullback.fst p b
  let pbar := pullback.snd p b
  have hpb : IsPullback a pbar p b := IsPullback.of_hasPullback p b
  have hYbar : topologicalKrullDim Ybar = 1 :=
    (topologicalKrullDim_pullback_eq_of_field p b).trans hYdim
  apply regularModelSemistable_of_quotientResidueField c x i hc hmin.1
  refine ⟨hred.geometrically_isReduced b a pbar hpb,
    hconn.geometrically_connectedSpace b a pbar hpb, hYbar, ?_⟩
  intro z
  rcases hpts z with hzs | hzm
  · exact Or.inl hzs
  · exact Or.inr (isOrdinaryDoublePoint_of_modelClosedFibre_multicross x D hsm hYbar.le hzm)

end Langlands.AbelianScheme

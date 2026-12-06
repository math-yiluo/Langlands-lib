import Langlands.Representation.Unramified.SphericalAveragedCoefficient
import Langlands.Representation.Unramified.PrincipalSeriesHecke
import Langlands.Representation.Conductor.OrderedUnramifiedProductComparison

/-! # Spherical coefficient of the scalar Borel principal series -/

noncomputable section

namespace Langlands.Unramified

open Correspondence MeasureTheory
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality sphericalSection value)
open Conductor.OrderedUnramifiedProductComparison (data data_ord lineEquiv principalSeriesEquiv)
open GeneralLinear.Iwasawa (IsUniformizingElement)

universe uF uV

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {r : ℕ}
  {π : F.Carrierˣ} (hπ : IsUniformizingElement (ValuativeRel.valuation F.Carrier) π)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q) (z : Fin (r + 1) → ℂˣ)

local notation "K" => sphericalOpenSubgroup F r
local notation "μ" => sphericalHaar F r
local notation "I" => Conductor.UnramifiedPrincipalSeries.principalSeries hπ r hq z

/-- The scalar Borel principal series and the normalized product of the rank-one
characters of the same Satake tuple are equivalent. -/
def scalarPrincipalSeriesEquiv : (I).Equiv (principalSeriesOfTuple F z) := by
  let X (i : Fin (r + 1)) : SmoothRep.{0, uF, 0} ℂ (GeneralLinear 1 F.Carrier) :=
    SmoothRep.of (SphericalExistence.blockCharacters F z i)
      (SphericalExistence.blockCharacters_isAdmissible F z i).1
  have hX (i : Fin (r + 1)) (g : GeneralLinear 1 F.Carrier) (w : X i) :
      (X i).representation g w =
        (Conductor.UnramifiedPrincipalSeries.character hπ (z i) (GeneralLinear.determinant g) : ℂ) • w := by
    change (↑(z i ^ F.canonicalTopologicalData.ord (GeneralLinear.determinant g)) : ℂ) • w =
      (↑(z i ^ Conductor.UnramifiedPrincipalSeries.ord hπ (GeneralLinear.determinant g)) : ℂ) • w
    exact congrArg (fun j : ℤ => (↑(z i ^ j) : ℂ) • w)
      (data_ord hπ (GeneralLinear.determinant g))
  exact principalSeriesEquiv hπ r hq z X (lineEquiv fun _ => LinearEquiv.refl ℂ ℂ) hX

/-- The standard Hecke elements act on spherical vectors of the scalar Borel
principal series by the scalars of its Satake tuple. -/
theorem corner_scalarPrincipalSeries_eq_smul (i : Fin (r + 2))
    (x : fixedVectors I (K).toSubgroup) :
    PairedHecke.corner F I (Conductor.UnramifiedPrincipalSeries.principalSeries_smooth hπ r hq z)
      (standardHeckeElement F r i) x = standardHeckeScalar F (Eigenvalues.ofTuple z) i • x := by
  let e := scalarPrincipalSeriesEquiv F hπ hq z
  let E := fixedVectorsEquiv e (K).toSubgroup
  let f := standardHeckeElement F r i
  let c := standardHeckeScalar F (Eigenvalues.ofTuple z) i
  let hI := Conductor.UnramifiedPrincipalSeries.principalSeries_smooth hπ r hq z
  let J := principalSeriesOfTuple F z
  let hJ := isSmooth_principalSeriesOfTuple F z
  let y := E x
  have hy : PairedHecke.corner F J hJ f y = c • y := Subtype.ext
    ((standardHecke_cornerAction_eq_sum F J hJ i y).trans
      (principalSeries_sum_labelledRep F z i y))
  apply E.injective
  calc
    E (PairedHecke.corner F I hI f x) = PairedHecke.corner F J hJ f y :=
      Hecke.cornerAction_equiv μ I hI K (sphericalOpenSubgroup_isCompact F r) hJ e f x
    _ = c • y := hy
    _ = E (c • x) := (map_smul E c x).symm

/-- The normalized spherical coefficient obtained by left averaging the spherical
section of the scalar Borel principal series. -/
def averagedBorelSphericalSection (g : GeneralLinear (r + 1) F.Carrier) : ℂ :=
  ∫ k in (K : Set _), value hπ r (sphericalSection hπ r hq z) (k * g) ∂μ

/-- A spherical vector in a smooth representation with the standard scalars of `z`
has compact-averaged coefficients given by the scalar Borel spherical coefficient. -/
theorem integral_translate_eq_averagedBorelSphericalSection_mul
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V} (hρ : IsSmooth ρ)
    (hs : ∀ i x, PairedHecke.corner F ρ hρ (standardHeckeElement F r i) x =
      standardHeckeScalar F (Eigenvalues.ofTuple z) i • x)
    (x : fixedVectors ρ (K).toSubgroup) (L : V →ₗ[ℂ] ℂ) (g : GeneralLinear (r + 1) F.Carrier) :
    (∫ k in (K : Set _), L (ρ (k * g) x) ∂μ) = averagedBorelSphericalSection F hπ hq z g * L x := by
  let y : fixedVectors I (K).toSubgroup :=
    ⟨sphericalSection hπ r hq z, fun k =>
      Conductor.UnramifiedPrincipalSeries.sphericalSection_fixed hπ r hq z k.property⟩
  let M : Conductor.UnramifiedPrincipalSeries.PrincipalSeries hπ r hq z →ₗ[ℂ] ℂ :=
    { toFun := fun f => value hπ r f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hy : M y = 1 := Conductor.UnramifiedPrincipalSeries.sphericalSection_one hπ r hq z
  have h := PairedHecke.integral_translate_eq_mul_of_standard F hρ
    (Conductor.UnramifiedPrincipalSeries.principalSeries_smooth hπ r hq z) hs
    (corner_scalarPrincipalSeries_eq_smul F hπ hq z) x y L M hy g
  have hM (k : GeneralLinear (r + 1) F.Carrier) : M (I (k * g) y) =
      value hπ r (sphericalSection hπ r hq z) (k * g) := by
    change value hπ r (I (k * g) (sphericalSection hπ r hq z)) 1 = _
    rw [Conductor.UnramifiedPrincipalSeries.rightTranslation, one_mul]
  simp only [hM] at h
  exact h

end Langlands.Unramified

import Langlands.Endoscopy.Classification.LocalAubertRayStep
import Langlands.Endoscopy.Classification.LocalPrincipalPairedPowers

/-! # Principal descent in paired matrix coordinates -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open TwistedAubert GeneralLinear PrincipalCuts SimultaneousTransfer Langlands.GroupScheme
open Aubert.ActualCutComplex ClassicalTits Langlands.LocalFactor CommonClosure CoTempered
open scoped PointInstances Classical PadicField.CanonicalLocalField
universe u v w i g r o a b d k m n

namespace PrincipalCuts.PairedAction
variable {F : Type k} [Field F] [TopologicalSpace F]
    {G T M O : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [IsAffine T.X.left] [IsAffineHom T.X.hom]
    [IsAffine M.X.left] [IsAffine O.X.left]
    {α : G ≅ G} {β : M ≅ M} {N : NormData α (Iso.refl T)}
    {Λ : Type u} {R : Index Λ} {l : Kind} {n : ℕ} {K : Type b} [NormedField K]
    (P : PairedAction N R l n K)

/-- Source chamber of the twisted matrix product in the prescribed coordinates. -/
def sourceChamber (L : LeviCoordinates α β) (B : BlockShape (l.dual.dim n)) (π : Kˣ) :
    Set (rationalPoints (geometricGroup M)) :=
  {m | let g := L.geometricInclusion m
       B.WeightChamber π (cutWeight B)
         (P.source g * P.source (rationalPoints.mapEquiv (geometricTwist α) g))}

/-- Ordinary chamber read in the basis of a relevant orientation. -/
def targetChamber (Q : LeviCoordinates (Iso.refl T) (Iso.refl O))
    (D : BlockShape (l.dim n)) (w : Fin D.length → ℤ) (j : Bool) (π : Kˣ) :
    Set (rationalPoints (geometricGroup O)) :=
  {m | let W := weylBasis K l n j
       D.WeightChamber π w (W⁻¹ * P.target (Q.geometricInclusion m) * W)}

end PrincipalCuts.PairedAction

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x}

namespace GLComparison.PrincipalData
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (A : Y.PrincipalData) (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]


set_option maxHeartbeats 4000000 in
/-- A paired matrix realization of one cut yields the whole step, including
ordinary reductivity and at once the central comparisons on every orientation. -/
theorem pairedStep (powers : PairedPowersStatement.{k,b,u,g,b,g,g})
    (motion : MeasuredMotionStatement.{k,g,g,b,g}) (line : NormLineStatement.{k})
    (full : FullMeasures P) (torus : S.TorusMeasures) (gal : N.GaloisStable)
    (s : Cuts x.G.degree) (hs : reflect s = s)
    {l : Kind} {n : ℕ} (hd : x.G.degree = l.dual.dim n)
    {Ω : Type b} [NormedField Ω] [CharZero Ω] (pair : PairedAction N x.G l n Ω)
    {U : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom] {β : U ≅ U}
    (lev : LeviCoordinates α β) (src : OrbitModel (A.cut s hs).M (A.cut s hs).τ β)
    (hsrc : LeviModel lev (A.cut s hs).data C.sourceModel src)
    (t : Fˣ) (z₀ : Fˣ →ₜ* Subgroup.center (A.cut s hs).M.X) :
    letI := H.topology
    let B₀ := Aubert.ActualCutComplex.shape (hd ▸ s : Cuts (l.dual.dim n))
    let p₀ := pairedProfile l (fun i : Fin n => cutWeight B₀ (B₀.coordinateBlock (left l.dual i)))
    let B₁ := BlockShape.ofLabels p₀
    let I := ↥(weyl x.G s)
    let W₀ := fun j : I => weylBasis Ω l n j.val
    let V := fun j : I => (A.descent (project x.G s j.val)).data
    let O := fun j : I => (A.ordinary (project x.G s j.val)).levi
    ∀ {T' : I → GroupScheme (Spec (CommRingCat.of F))}
      [∀ j, IsAffine (T' j).X.left] [∀ j, LocallyOfFiniteType (T' j).X.hom]
      (Q : ∀ j, LeviCoordinates (Iso.refl T) (Iso.refl (T' j)))
      (dst : ∀ j, OrbitModel (O j) 1 (Iso.refl (T' j)))
      (w₀ : ∀ j, Fˣ →ₜ* Subgroup.center (O j).X)
      (align : ∀ j, RayAlignment N lev (Q j) src (dst j) z₀ (w₀ j))
      (χ : I → CentralParameter F)
      {E' : Type b} [Field E'] [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
      (ρ : (D.gl x).glGroup.X →* Langlands.GeneralLinear (l.dual.dim n) E.Carrier)
      (ρ' : I → (connected (B.group x)).X →ₜ* Langlands.GeneralLinear (l.dim n) E')
      (φ : E.Carrier →+* Ω) (ψ : E' →+* Ω) (π : Ωˣ) (a : E.Carrierˣ) (y : E'ˣ),
      (∀ j, LeviModel (Q j) (V j) J.targetModel (dst j)) →
      (∀ g, g ∈ lev.geometricGroupMap.range ↔ pair.source g ∈ B₀.leviSubgroup Ω) →
      (∀ j g, g ∈ (Q j).geometricGroupMap.range ↔ (W₀ j)⁻¹ * pair.target g * W₀ j ∈ B₁.leviSubgroup Ω) →
      IsEmbedding φ → IsEmbedding ψ →
      (∀ g, pair.source (C.sourceModel.extend g) = Matrix.GeneralLinearGroup.map φ (ρ g)) →
      (∀ j g, (W₀ j)⁻¹ * pair.target (J.targetModel.extend g) * W₀ j =
         Matrix.GeneralLinearGroup.map ψ (ρ' j g)) →
      Units.map φ.toMonoidHom a = π → Units.map ψ.toMonoidHom y = π →
      ‖(π : Ω)‖ < 1 → (∀ σ, Units.map (pair.coeff σ).toMonoidHom π = π) →
      (∀ X, MatrixPowers G (A.cut s hs).data C.sourceModel true B₀ ρ (fun i => a ^ cutWeight B₀ i) X →
        (A.cut s hs).MatrixRay C.sourceModel (z₀ t) X) →
      (∀ j, ∃ σ, (V j).FixedBlocks B₁ (ρ' j) σ) → ValuativeRel.valuation E' (y : E') < 1 →
      (∀ j, (ρ' j ((V j).chart.i (w₀ j t).val)).val =
        Matrix.diagonal (fun i => (↑(y ^ (2 * p₀ i)) : E'))) →
      (∀ (Z : PairedWeights (k := l) (n := n) B₁ (↑(B₀.length - 1))),
        (∀ i, Z.w (B₁.coordinateBlock i) = p₀ i) → ∀ j (k : ℕ), 0 < k →
        let X := pair.sourceChamber lev B₀ (π ^ k)
        let Y := pair.targetChamber (Q j) B₁ Z.w j.val (π ^ k)
        (align j).Compares X Y ∧
          (χ j).OnChambers M C J (A.cut s hs).data (V j) (src.chamber X) ((dst j).chamber Y) z₀ (w₀ j)) →
      A.RayStep M C J s hs := by
  let := H.topology
  intro B₀ p₀ B₁ I W₀ V O T' _ _ Q dst w₀ align χ E' _ _ _ _ ρ ρ' φ ψ π a y hdst him him'
    hφ hψ hρ hρ' ha hy hπ hf ht hblocks hsmall scalar compare
  obtain ⟨A₀,A₁,Z,h₀,h₁,hw,hX,hY,hpin⟩ := powers lev pair s hd hs Q (A.cut s hs).data V
    C.sourceModel J.targetModel src dst ρ (fun j => (ρ' j).toMonoidHom) φ ψ π a y hsrc hdst
    him him' hφ hψ hρ hρ' ha hy hπ hf
  let X := fun k : ℕ => A₀.chamber (π ^ k) (cutWeight B₀)
  let X' := fun (j : I) (k : ℕ) => (A₁ j).chamber (π ^ k) Z.w
  refine ⟨fun j => (hdst j).reductive J.e.continuous,z₀ t,fun j => w₀ j t,
    fun k => src.chamber (X k),fun j k => (dst j).chamber (X' j k),fun j => (χ j).value t,
    ht _ hX,?_,?_⟩
  · intro j
    obtain ⟨σ,hfix⟩ := hblocks j
    refine .ofFixed B₁ (ρ' j) σ hfix (fun i => y ^ (2 * Z.w i)) ?_ ?_ (hY j)
    · apply Units.ext
      rw [scalar j, B₁.coe_blockScalar]
      exact congrArg Matrix.diagonal (funext fun i =>
        congrArg (fun q : ℤ => (↑(y ^ (2 * q)) : E')) (hw i).symm)
    · intro i j hij
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
      apply zpow_right_strictAnti₀ (Iwasawa.valuation_pos (ValuativeRel.valuation E') y) hsmall
      exact mul_lt_mul_of_pos_left (Z.anti hij) (by decide)
  · intro k hk
    obtain ⟨hx,hy',pin⟩ := hpin k hk
    refine ⟨pin,fun j => ?_⟩
    have ex : X k = pair.sourceChamber lev B₀ (π ^ k) := by
      ext m
      change (∀ i, B₀.WeightChamber _ _ (A₀.value i _)) ↔ _
      rw [Unique.forall_iff, show (default : Unit) = () from rfl, h₀]
      rfl
    have ey : X' j k = pair.targetChamber (Q j) B₁ Z.w j.val (π ^ k) := by
      ext m
      change (∀ i, B₁.WeightChamber _ _ ((A₁ j).value i _)) ↔ _
      rw [Unique.forall_iff, show (default : Unit) = () from rfl, h₁]
      rfl
    have h := compare Z hw j k hk
    dsimp only at h
    rw [← ex, ← ey] at h
    exact (align j).centralRay motion line t k full torus gal hsrc (hdst j) hx (hy' j) h.1 h.2

end GLComparison.PrincipalData

namespace ParameterCharts.Pinned
variable {P : StarPlace.{b,u} W} {M : StarFieldModels P B}
    {C : ParameterCharts.{u,v,w,i,g,r,o,a,b,d,k} D z M} {β : ℂ}
    (J : C.Pinned β) {s : Cuts x.G.degree}

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

/-- Supply the twisted matrix implication of `pairedStep` at the degree of
the chosen paired representation, using the target of the pinned comparison. -/
theorem pairedMatrixRay (base : PinnedRayStatement.{b}) (hs : reflect s = s)
    (π : P.E.fieldˣ) (fixed : C.ctx.σ (π : P.E.field) = π)
    (small : letI := (fieldData P.F P.E).valuativeRel
             ValuativeRel.valuation P.E.field (π : P.E.field) < 1)
    {a : Subgroup.center (J.cuts s hs).M.X} (ha : a = J.central hs π)
    {n : ℕ} (hd : x.G.degree = n) :
    letI := C.ga; letI := C.gt; letI := C.gh
    letI := C.ta; letI := C.tt; letI := C.th
    letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
    letI := (fieldData P.F P.E).topology
    let B₀ := Aubert.ActualCutComplex.shape (hd ▸ s : Cuts n)
    let ρ : (D.gl x).glGroup.X →* Langlands.GeneralLinear n P.E.field :=
      hd ▸ J.X.Y.target.symm.toMonoidHom
    ∀ X, MatrixPowers C.G (J.cuts s hs).data C.charts.C'.sourceModel true B₀ ρ
      (fun i => π ^ cutWeight B₀ i) X →
      (J.cuts s hs).MatrixRay C.charts.C'.sourceModel a X := by
  subst n
  subst a
  exact fun X => J.matrixRay base hs π fixed small X

end ParameterCharts.Pinned
end PacketTable
end Langlands.Endoscopy.Classification

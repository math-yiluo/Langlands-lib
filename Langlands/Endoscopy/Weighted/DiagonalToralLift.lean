import Langlands.Endoscopy.Weighted.DiagonalDilation
import Langlands.Endoscopy.Weighted.QuotientGaloisAction
import Langlands.Endoscopy.Weighted.DiagonalInduction

/-! # The generic toral lift of a tuple of diagonal sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard DiagonalPencil
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 13000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] (B : R.DiagonalModel π n)
    (F E L : Type*) [Field F] [Field E] [Field L]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]

local notation "I" => Fin (Module.finrank ℤ D.X)

/-- The quotient of the global Galois group defining the root action. -/
def projection : Gal(L/F) →* Γ :=
  B.twist.d.comp (B.twist.P.deckProj true F E L)

theorem projection_surjective [Normal F L] : Function.Surjective (B.projection F E L) :=
  B.twist.surjective.comp (B.twist.P.deckProj_surjective true F E L)

theorem projection_cover (τ : Gal(L/E)) : B.projection F E L (τ.restrictScalars F) = 1 := by
  have h : τ.restrictScalars F ∈ (B.twist.P.deckProj true F E L).ker :=
    (B.twist.P.mem_ker_deckProj true F E L _).mpr (fun y => τ.commutes y)
  exact (congrArg B.twist.d (MonoidHom.mem_ker.mp h)).trans (map_one _)

variable [Algebra B.k L] [Algebra (B.twist.P.rationalPatch true) L]

/-- A regular lift at the generic point, with its corrected character action
and an elliptic Weyl element coming from the cover field. -/
structure GenericLift (x : I → B.twist.P.Pair) where
  vector : ToralPoint D L
  regular : ToralRegular vector
  image : R.endoscopicChart.point B.k vector = B.twist.P.genericPoint true L B.data.T x
  descent : ToralGaloisAction (ρ.comp (B.projection F E L)) S vector
  elliptic : ∃ τ : Gal(L/E), descent.action (τ.restrictScalars F) ∈ leviWeyl D S ∧
    IsLeviElliptic S (descent.action (τ.restrictScalars F))

variable [Algebra B.k F] [IsScalarTower B.k F L]
    [IsScalarTower (B.twist.P.rationalPatch true) E L]
    [IsScalarTower B.k (B.twist.P.rationalPatch true) L] [IsGalois E L] [IsSepClosed L]

theorem genericLift_nonempty (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} (J : B.Jet Z N)
    {x : I → B.twist.P.Pair} (hx : J.Sections m x) : Nonempty (B.GenericLift F E L x) := by
  have hL : IsUnit (Nat.card D.datum.weylGroup : L) := by simpa using hW.map (algebraMap B.k L)
  have ha := B.twist.P.monodromy_of_sections E L B.data.T B.data.aux B.exponent B.twist.degree hW
    (m := m) (x := x) hx.section_mem hx.auxiliary_value
  obtain ⟨X, hX⟩ := ha.1
  let p := B.projection F E L
  have hc : R.endoscopicChart.MatchesAction (ρ.comp p) (R.endoscopicAction.comp p) :=
    fun τ => R.endoscopic_matches (p τ)
  have hs (τ) : ((ρ.comp p) τ).indexEquiv '' S = S := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (R.endoscopic_closed.stable (p τ) j).mpr hj
    · obtain ⟨j, rfl⟩ := ((ρ.comp p) τ).indexEquiv.surjective i
      exact fun hj => ⟨j, (R.endoscopic_closed.stable (p τ) j).mp hj, rfl⟩
  let A := ha.galoisAction hX hL hc hs
    (B.twist.P.genericPoint_equivariant true L F E B.data.linear hx.compatible)
  refine ⟨X, ha.regular hX, hX, A, ha.elliptic_element hX A hL ?_⟩
  intro τ
  exact (congrArg ρ (B.projection_cover F E L τ)).trans (map_one _)

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel

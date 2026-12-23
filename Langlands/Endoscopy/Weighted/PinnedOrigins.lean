import Langlands.Endoscopy.Weighted.PinnedGalois
import Langlands.Endoscopy.Weighted.ToralClasses
import Langlands.Endoscopy.Weighted.PrincipalSquareRoot

/-! # Joint diagonalization of pinned origins -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard LocalField PrimeDescent PinnedTransition Langlands.Ngo
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I}
local notation "K" => SeparableClosure F

/-- Root values admit compatible square roots and the two toral points use
the same Weyl correction to the prescribed Galois action. -/
structure RootComparison (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut)
    (S : Set D.I) (X Y : ToralPoint D K) (s : D.I → Kˣ) : Prop where
  sq (i : D.I) : (s i : K) ^ 2 = Y (D.datum.root i) / X (D.datum.root i)
  opposite (i j : D.I) : D.datum.root i = -D.datum.root j → s i = s j
  equivariant (σ : Gal(K/F)) (i j : D.I) :
    σ (X (D.datum.root i)) = X (D.datum.root j) →
    σ (Y (D.datum.root i)) = Y (D.datum.root j) → σ (s i : K) = (s j : K)
  action (σ : Gal(K/F)) : ∃ w ∈ leviWeyl D S,
    (∀ χ, X ((w * (ρ (π.proj σ)).weightEquiv) χ) = σ (X χ)) ∧
    ∀ χ, Y ((w * (ρ (π.proj σ)).weightEquiv) χ) = σ (Y χ)

namespace LocalLevi
variable {C : LocalLevi π ρ S} {X Y : ToralPoint D (SeparableClosure F)}
    {s : D.I → (SeparableClosure F)ˣ}

local instance affineBaseChange : IsAffineHom ((GroupScheme.baseChange
    (algebraBaseMap F (SeparableClosure F))).obj C.M).X.hom := by
  change IsAffineHom (Limits.pullback.snd C.M.X.hom (algebraBaseMap F K))
  infer_instance

local notation "p" => C.P.toSplitPinning
variable {z y : RegularCartan C.P.toSplitPinning}

private theorem square (h : RootComparison π ρ S X Y s)
    (hz : z.x = C.L.coordinates X) (hy : y.x = C.L.coordinates Y) :
    SquareRatio z y (fun i => s (C.L.index i)) where
  sq i := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
    change (_ : K) = y.x (toralLinear K ((p).rootDatum.root i)) /
      z.x (toralLinear K ((p).rootDatum.root i))
    rw [hz, hy, ← C.L.root, C.L.coordinates_apply, C.L.coordinates_apply]
    exact h.sq _
  opposite i j e := h.opposite _ _ (C.L.weight.injective (by rw [map_neg, C.L.root, C.L.root, e]))

private theorem move_coordinates (σ : Gal(K/F)) {v : D.X ≃ₗ[ℤ] D.X}
    {w : (p).rootDatum.weylGroup} (hw : w.val.weightEquiv = C.L.conjugate v)
    (hx : ∀ χ, X ((v * (ρ (π.proj σ)).weightEquiv) χ) = σ (X χ)) :
    C.L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) X) =
      (C.L.coordinates X).comp (toralAction K (p).rootDatum w) := by
  apply toralAlgHom_ext K
  intro ψ
  obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
  rw [AlgHom.comp_apply, toralAction_linear, C.L.coordinates_apply]
  change σ (X ((ρ (π.proj σ)).weightEquiv.symm χ)) =
    C.L.coordinates X (toralLinear K (w.val.weightEquiv (C.L.weight χ)))
  rw [hw, C.L.conjugate_apply, C.L.coordinates_apply, ← hx, LinearEquiv.mul_apply,
    LinearEquiv.apply_symm_apply]

private theorem move_index (σ : Gal(K/F)) {v : D.X ≃ₗ[ℤ] D.X}
    {w : (p).rootDatum.weylGroup} (hw : w.val.weightEquiv = C.L.conjugate v)
    (i : C.P.rootIndex) :
    D.datum.root (C.L.index (w.val.indexEquiv ((C.P.galoisAction σ).indexEquiv i))) =
      (v * (ρ (π.proj σ)).weightEquiv) (D.datum.root (C.L.index i)) := by
  apply C.L.weight.injective
  rw [C.L.root, RootPairing.Equiv.root_indexEquiv_eq_smul]
  change w.val.weightEquiv ((p).rootDatum.root ((C.P.galoisAction σ).indexEquiv i)) = _
  have he : (p).rootDatum.root ((C.P.galoisAction σ).indexEquiv i) =
      (C.P.galoisAction σ).weightEquiv ((p).rootDatum.root i) :=
    ((C.P.galoisAction σ).root_weightMap_apply _ _ i).symm
  rw [he, ← C.L.root, C.levi.action, hw, C.L.conjugate_apply, LinearEquiv.mul_apply]

private theorem compatible (h : RootComparison π ρ S X Y s)
    (hz : z.x = C.L.coordinates X) (hy : y.x = C.L.coordinates Y)
    (A : KostantChart (Gal(K/F)) (Points K C.M) (Additive (lieKernel C.M K)) z)
    (E : KostantChart (Gal(K/F)) (Points K C.M) (Additive (lieKernel C.M K)) y)
    (hA : ∀ σ : Gal(K/F), ∃ z' : RegularCartan p,
      A.lie (σ • A.lie.symm z.vector) = z'.vector ∧
      z'.x = C.L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) X))
    (hE : ∀ σ : Gal(K/F), ∃ y' : RegularCartan p,
      E.lie (σ • E.lie.symm y.vector) = y'.vector ∧
      y'.x = C.L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) Y)) :
    PinnedTransition.CommonAction (P := C.P) A E (fun i => s (C.L.index i)) := by
  intro σ
  obtain ⟨v, hv, hx, hY⟩ := h.action σ
  have hm := Subgroup.mem_map_of_mem C.L.conjugate hv
  rw [C.L.weyl_image] at hm
  obtain ⟨w, hw⟩ := hm
  change w.val.weightEquiv = C.L.conjugate v at hw
  obtain ⟨z', ez, hz'⟩ := hA σ
  obtain ⟨y', ey, hy'⟩ := hE σ
  refine ⟨w, z', y', ez, ey, ?_, ?_, fun i => h.equivariant σ _ _ ?_ ?_⟩
  · rw [hz', hz, move_coordinates σ hw hx]
  · rw [hy', hy, move_coordinates σ hw hY]
  · rw [move_index σ hw i, hx]
  · rw [move_index σ hw i, hY]

private theorem diagonalizes_of_action {x : RationalLie.Space C.M} {g : Points K C.M}
    (hz : z.x = C.L.coordinates X)
    (hg : g • Lie.kernelBaseChangeLinearEquiv F K C.M K z.vector = (extend K C.M x).val) :
    C.Diagonalizes x X g⁻¹ := by
  refine ⟨z.ξ, hz ▸ z.tangent, ?_⟩
  change g⁻¹ • (extend K C.M x).val = _
  rw [← hg, inv_smul_smul]
  exact Lie.kernelBaseChangeLinearEquiv_target F K K C.P.inclusion (Additive.ofMul z.ξ)

end LocalLevi

namespace LocalLieFamily
variable {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b b' : RegularParameter π ρ S} {X Y : ToralPoint D (SeparableClosure F)}

/-- The distinguished representatives match up to rational Levi conjugacy. -/
theorem origins {s : D.I → Kˣ} (h : RootComparison π ρ S X Y s)
    (hb : toralOrbit S X = b.val) (hb' : toralOrbit S Y = b'.val)
    (hx : ToralRegular X) (hy : ToralRegular Y) :
    ∃ n : rationalPoints C.M, C.JointDiagonalization X Y (U.y b) (n • U.y b') := by
  obtain ⟨z, hz, -, A, hA, hA', hX, a, -⟩ := U.represents b X hb
  obtain ⟨y, he, -, E, hE, hE', hY, d, -⟩ := U.represents b' Y hb'
  have hr := LocalLevi.square h hz he
  have ha := LocalLevi.compatible h hz he A E a d
  obtain ⟨g, m, hm, hg, hmg⟩ := common_transport A E U.r (fun σ => (C.levi.pinned σ).based)
    C.weylM U.units hr ha hA hE (X := extend K C.M (U.y b)) (Y := extend K C.M (U.y b')) hX hY
  rw [hA'] at hg
  rw [hE'] at hmg
  obtain ⟨q, hq⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K C.M m⁻¹).mpr
    (fun σ => by change σ • m⁻¹ = m⁻¹; rw [smul_inv', hm])
  refine ⟨(AffineWeil.sectionsCoeffEquiv F C.M).symm q, hx, hy, g⁻¹,
    LocalLevi.diagonalizes_of_action hz hg, LocalLevi.diagonalizes_of_action he ?_⟩
  rw [extend_smul, MulEquiv.apply_symm_apply, hq, ← hmg, mul_smul, inv_smul_smul]
  rfl

end LocalLieFamily

namespace PrimeDescent.UnramifiedStage.ToralMatch
open toralCoordinate
variable {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
    [IsScalarTower F P.K (SeparableClosure P.K)] {π' : UnramifiedQuotient P.K Γ}
    {n : ℕ} {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure P.K)}

/-- The principal square roots and common toral chart supply the comparison
over the unramified stage. -/
theorem rootComparison (h : P.ToralMatch n X Y)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → algebraicExtensionAddValuation F K (d : K) = 0)
    (hπ : ∀ τ, π.proj (scalarRestriction P.closureEquiv τ) = π'.proj τ)
    (b' : RegularParameter π' ρ S) (hy : toralOrbit S Y = b'.val)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} (he : ToralChart S ρ π.proj X e) :
    RootComparison π' ρ S (P.values.comp X) Y (h.rootSqrt hv) where
  sq i := (h.rootSqrt_spec hv i).sq
  opposite _ _ eq := h.rootSqrt_neg hv eq
  equivariant τ _ _ hx hy := h.rootSqrt_map hv τ hx hy
  action τ := by
    obtain ⟨⟨w, hw, eq⟩, hx⟩ := he (scalarRestriction P.closureEquiv τ)
    rw [hπ] at eq
    refine ⟨w, hw, fun χ => ?_, fun χ => ?_⟩
    · have hu := hx χ
      rw [eq] at hu
      change P.closureEquiv (X _) = τ (P.closureEquiv (X χ))
      rw [← scalarRestriction_apply]
      exact congrArg P.closureEquiv hu
    · have hu := h.action hv hπ b' hy he τ χ
      rw [eq] at hu
      exact hu

end PrimeDescent.UnramifiedStage.ToralMatch

end Langlands.Endoscopy.Weighted

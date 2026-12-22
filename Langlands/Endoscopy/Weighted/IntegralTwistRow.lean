import Langlands.Endoscopy.Weighted.DiagramMatchingRow
import Langlands.Endoscopy.Weighted.TransportedTwistProof

/-! # The ambient Jordan factors at integral twists of a matching row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular} {T : HyperspecialTwistData D.M B}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "𝔤" => Additive (lieKernel D.G (SeparableClosure F))
local notation "i₀" => twistRationalMap F D.G

/-- The actual integral Levi coordinate of the torsion point, together
with the lift of the exponential into its rational neutral centralizer. -/
structure IntegralTwistRow (R : CompactOrigin P.R H) (L : RationalLevi P T)
    (E : DiagramExponential D.G) (y : D.G.affinePoints 𝔸) (x : 𝔤) where
  k : rationalPoints D.G
  level : k ∈ D.M.integralPoints
  base : B.left (i₀ k) T.origin = B.conj y⁻¹ T.base
  u : rationalPoints D.G
  domain : x ∈ E.domain
  exp : i₀ u = E.exp x
  neutral : u ∈ rationalTwistSubgroup i₀ T.N y
  jordan : IsTwistedJordan (residueChar F) P.R.space R.x
    (L.point (descentPoint B E.exp T.base y x)) (L.point (B.conj y⁻¹ T.base)) (L.f u)

namespace IntegralTwistRow
variable {L : RationalLevi P T} {E : DiagramExponential D.G}
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {x x₀ : Additive (lieKernel D.G (SeparableClosure F))}

private theorem fixed (g : D.G.affinePoints 𝔸) (hg : g ∈ T.N) :
    g ∈ B.centralizer T.base := by
  obtain ⟨d, rfl⟩ := hg
  rw [B.mem_centralizer_iff_ad_eq]
  change (B.ad T.base).toMonoidHom (T.D.affinePointsTarget T.i 𝔸 d) = _
  rw [T.action, affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
    ← Grp.comp_hom_hom, T.neutral.comp_eq]

private theorem commutes (u : rationalPoints D.G) (hu : u ∈ rationalTwistSubgroup i₀ T.N y) :
    B.right (B.conj y⁻¹ T.base) (i₀ u) = B.left (i₀ u) (B.conj y⁻¹ T.base) := by
  have hf : i₀ u ∈ B.centralizer (B.conj y⁻¹ T.base) := by
    obtain ⟨g, hg, he⟩ := hu
    change y * g * y⁻¹ = i₀ u at he
    rw [← he]
    change B.conj _ (B.conj _ _) = _
    rw [← B.conj_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, B.conj_mul]
    exact congrArg (B.conj y⁻¹) (show B.conj g T.base = T.base from fixed (T := T) g hg)
  rw [B.right_eq_left_ad, (B.mem_centralizer_iff_ad_eq _ _).mp hf]

private theorem lift (hd : x₀ ∈ E.domain) (hn : E.exp x₀ ∈ T.N)
    (hx : x ∈ transportedClass Γ (lieOrbit T.N x₀) y) :
    x ∈ E.domain ∧ ∃ u : rationalPoints D.G, i₀ u = E.exp x ∧ u ∈ rationalTwistSubgroup i₀ T.N y := by
  obtain ⟨hr, n, hn', he⟩ := hx
  have he' : y • (n • x₀) = x := by rw [he, smul_inv_smul]
  have hd' : x ∈ E.domain := he' ▸ E.stable y _ (E.stable n _ hd)
  have hfix : E.exp x ∈ GaloisPoint.fixedSubgroup F (SeparableClosure F) D.G := by
    intro σ
    change σ • E.exp x = E.exp x
    rw [E.galois σ _ hd', hr σ]
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) D.G _).mpr hfix
  obtain ⟨u, rfl⟩ := (rationalCoeffEquiv F D.G).surjective z
  change i₀ u = E.exp x at hz
  refine ⟨hd', u, hz, n * E.exp x₀ * n⁻¹, T.N.mul_mem (T.N.mul_mem hn' hn) (T.N.inv_mem hn'), ?_⟩
  change y * (n * E.exp x₀ * n⁻¹) * y⁻¹ = i₀ u
  rw [hz, ← he', E.conjugate _ _ (E.stable n _ hd), E.conjugate _ _ hd]

/-- The torsion point maps into the ambient hyperspecial coset. -/
theorem unit (A : IntegralTwistRow R L E y x) : L.point (B.conj y⁻¹ T.base) ∈ P.R.coset := by
  have hk := A.level
  rw [L.intersection] at hk
  refine ⟨L.f A.k, hk, ?_⟩
  have h₀ : T.origin ∈ twistedCoset B (i₀).range T.origin := ⟨1, Subgroup.one_mem _, B.one_left _⟩
  rw [← A.base, L.left _ _ h₀, L.origin]
  rfl

/-- Recover a decomposition for each rational Lie representative from
its orbit condition and the ambient power tests on the row. -/
theorem exists_of_row (W : DiagramRowRealization C M j L E x₀)
    (hd : x₀ ∈ E.domain) (hn : E.exp x₀ ∈ T.N)
    (hy : y ∈ twistLocus Γ ⊤ T.I) (hk : B.conj y⁻¹ T.base ∈ T.unit)
    (hx : x ∈ transportedClass Γ (lieOrbit T.N x₀) y) : Nonempty (IntegralTwistRow R L E y x) := by
  obtain ⟨_, ⟨k, hl, rfl⟩, he⟩ := hk
  change B.left (i₀ k) T.origin = B.conj y⁻¹ T.base at he
  have hξ : B.conj y⁻¹ T.base ∈ twistedCoset B (i₀).range T.origin := ⟨_, ⟨k, rfl⟩, he⟩
  obtain ⟨hx', u, hu, hm⟩ := lift hd hn hx
  refine ⟨k, hl, he, u, hx', hu, hm, ?_, ?_, W.torsion y hy, W.unipotent u ⟨x, hx', hu.symm⟩⟩
  · rw [descentPoint, ← hu, L.left _ _ hξ]
  · rw [← L.right _ _ hξ, ← L.left _ _ hξ, commutes u hm]

end IntegralTwistRow
end Langlands.Endoscopy.Weighted.Unramified

import Langlands.Endoscopy.Weighted.FacetLowerCell

/-! # The inner face terms as sums over the cells of a parabolic of the Levi

The inner term of a face as a combination of slice integrals in the Levi (Waldspurger 2009, §5.3,
proof of Lemme 5.1, (3)–(9)). See `FacetLowerSum.md`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] lieSpaceTop

section Flat

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {s : Transport T k}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- A restricted transport has the same flats: they depend only on the weights. -/
theorem Transport.Restricts.flat_eq {h : T ⊆ R} (hs : t.Restricts s h) (S' : Set D.I) :
    s.flat e S' = t.flat e S' := by
  ext x
  change (x ∈ geometricFlat e S' ∧ ∀ τ z, e x ((s.weight τ).baseChange ℤ ℚ _ _ z) = e x z) ↔
    (x ∈ geometricFlat e S' ∧ ∀ τ z, e x ((t.weight τ).baseChange ℤ ℚ _ _ z) = e x z)
  simp only [hs.weight]

/-- A vector of a flat of the restricted transport, as a vector of the same flat of `t`. -/
def Transport.Restricts.liftFlat {h : T ⊆ R} (hs : t.Restricts s h) {S' : Set D.I}
    (H : s.flat e S') : t.flat e S' :=
  ⟨H.val, by rw [← hs.flat_eq S']; exact H.property⟩

@[simp] theorem Transport.Restricts.coe_liftFlat {h : T ⊆ R} (hs : t.Restricts s h)
    {S' : Set D.I} (H : s.flat e S') : (hs.liftFlat H : V) = H := rfl

end Flat

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k}
  {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance bs {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

omit [FiniteDimensional ℝ V] in
private theorem regularIn_mono {S' R' T' : Set D.I} {M : Chart S' P} {z : RationalLie.Space M.G}
    (h : M.RegularIn R' z) (hT : T' ⊆ R') : M.RegularIn T' z := by
  obtain ⟨X, g, hX, hg⟩ := h
  exact ⟨X, g, fun a => hX ⟨a.val, hT a.property⟩, hg⟩

omit [FiniteDimensional ℝ V] in
private theorem closed_orbit (J : Y.Parabolic T q) {z : RationalLie.Space Y.M.G}
    (hr : Y.M.RegularIn R z) : IsClosed (orbit (rationalPoints J.L.G) (J.point z)) := by
  obtain ⟨X, g, -, hg⟩ := hr
  have h : (Y.M.rechart g⁻¹).IsToralVector z := by
    refine ⟨X, ?_⟩
    rw [Chart.rechart_expand, ← hg]
    change _ = (adjoint Y.M.G _ g⁻¹ * adjoint Y.M.G _ g) _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  exact RationalLie.closed_orbit_semisimple_local _ (h.semisimple.map J.j)

namespace Slice

variable {J : Y.Parabolic T q} (L : J.Slice s v d)
  (z : RationalLie.Space Y.M.G) (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
  {b : ℕ} {a : Fin b → InnerFace S T q} (Q' : ∀ j, Y.Parabolic (a j).levi (a j).roots)

/-- **An inner face term as a sum over cells** (Waldspurger 2009, §5.3, proof of Lemme 5.1,
(3)–(9)). If the cells `Q₂(F) K'_c n_c` of representatives `r c` partition the ambient group, the
inner term of the face `j` is the sum over the cells of `mes(K'_c) / mes(L₂(F) ∩ n_c K n_c⁻¹)`
times the slice integral of `L₂ c` on the moved compact `K'_c` at the test `ψ₂ c`. -/
theorem innerTerm_eq_sum_cells (hr : RadicalIntegralStatement.{i,x,y,r,u})
    (hcl : IsClosed (orbit (rationalPoints J.L.G) (J.point z)))
    (m₀ : OrbitMeasure J.model (J.point z)) (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b)
    (hreg : Y.M.RegularIn T z)
    {q₂ : Set D.I} (J₂ : L.inherited.Parabolic (a j).levi q₂)
    (hz₂ : J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
    (mL : OrbitMeasure J₂.model (J₂.point z))
    (hm : mL.dt = m₀.dt.map (J₂.centralizerEquiv z hz).symm)
    (du : Measure (rationalPoints J₂.U)) [du.IsHaarMeasure]
    (hw : ∀ g, (Q' j).faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g)
    (hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q' j).heightVector (rationalPoints.map J.l p * g) -
          (Q' j).heightVector (rationalPoints.map J.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g')
    (hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q' j).heightVector x))
    {Z₁ : Residual s v} {U₁ : L.inherited.At Z₁} (j₁ : U₁.Inclusion U)
    (hj : ∀ x, rationalPoints.map j₁.j x = rationalPoints.map J.l x)
    (hc : Y₀.f.Restricts L.inherited.f (j₁.trans i).sub (j₁.trans i).j)
    {nc : ℕ} {a' : Fin nc → CellMotion s t₀ v}
    {r : ∀ c, Inherited.Representative (j₁.trans i) (a' c)} (hC : J₂.Cells (j₁.trans i) r)
    {s₂ : Fin nc → Transport (a j).levi k} (L₂ : ∀ c, J₂.Slice (s₂ c) (a' c).target d)
    [∀ c q, Finite (s.grade (a' c).target q)] [∀ c, Finite ((s₂ c).grade (a' c).target d)]
    {w : Fin nc → D.X →ₗ[ℤ] ℤ} {cc : Fin nc → ℕ}
    (M : ∀ c, J₂.RadicalMeasure (r c).moved (w c) d (cc c))
    (hw₀ : ∀ c, ∀ x : (a j).levi, w c (D.datum.root x) = 0)
    (ψ₂ : ∀ c, s.flat e (a j).levi → Equiv.Perm (t₀.grade (a' c).target d) →
      (s₂ c).grade (a' c).target d → ℂ)
    (hψ : ∀ c, ∀ g : (r c).moved.compact.K,
      ψ₂ c (J₂.heightVector g.val) ((r c).inclusion.action d g) =
        s.radicalTest (s₂ c) J₂.sub (w c) (a' c).target d (cc c)
          ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T) ((a j).kernel t e)
            ψ (rationalPoints.map J.l (r c).n) (j₁.trans i).transport
            ((Q' j).heightVector
              (rationalPoints.map J.l (r c).n * (j₁.map ((r c).base g)).val))
            ((j₁.trans i).action d ((r c).base g)) ∘ ((a' c).move d).symm)) :
    L.innerTerm z hz m₀ Q' U i ψ j =
      ∑ c, (((r c).moved.volume / J₂.leviMass U₁ (r c).n : ℝ) : ℂ) *
        (L₂ c).integral z hz₂ mL (r c).moved (r c).inclusion (ψ₂ c) := by
  obtain ⟨hint, heq⟩ := L.innerTerm_eq_integral z hz Q' m₀ hcl U i ψ j
  refine heq.trans ((congrArg (fun x => (lieDiscriminantFactor F (J.point z) : ℂ) * x)
    (J₂.integral_eq_sum_cells z hz m₀ mL hm du (j₁.trans i) hC _ hint)).trans
    ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_)))
  exact L.innerTerm_cell z hz Q' hr hcl m₀ U i ψ j hreg J₂ hz₂ mL hm du hw hq hp j₁ hj hc (r c)
    (hC.2 c) (L₂ c) (M c) (hw₀ c) (ψ₂ c) (hψ c)

/-- **An inner face term as a sum of slice integrals in the Levi** (Waldspurger 2009, §5.3,
proof of Lemme 5.1, (3)–(9)). The form of `innerTerm_eq_sum_cells` in which the test of each cell
is written through a function `Φ c` of the height and of the outer permutation, equal to the
translated kernel test of the cell: the test `ψ₂ c` at a height `H` of `J₂` and a permutation `σ'`
of the outer grade at the target sends `z` to the radical test of `Φ c` at `H`, regarded as a
height of `Q' j`, and at `σ'` carried back to the outer grade at `v`. Here the face weights of
`Q' j` and `J₂` agree on the Levi (`hw`), so do their heights (`hv`), and the Levi fixes the base
point `v₀` compatibly (`hn`). -/
theorem innerTerm_eq_sum_slices (hr : RadicalIntegralStatement.{i,x,y,r,u})
    (hcl : IsClosed (orbit (rationalPoints J.L.G) (J.point z)))
    (m₀ : OrbitMeasure J.model (J.point z)) (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b)
    (hreg : Y.M.RegularIn T z)
    {q₂ : Set D.I} (J₂ : L.inherited.Parabolic (a j).levi q₂)
    (hz₂ : J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
    (mL : OrbitMeasure J₂.model (J₂.point z))
    (hm : mL.dt = m₀.dt.map (J₂.centralizerEquiv z hz).symm)
    (du : Measure (rationalPoints J₂.U)) [du.IsHaarMeasure]
    (hw : ∀ g, (Q' j).faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g)
    (hv : ∀ g : rationalPoints J.L.G,
      ((Q' j).heightVector (rationalPoints.map J.l g) : V) = (J₂.heightVector g : V))
    (hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q' j).heightVector (rationalPoints.map J.l p * g) -
          (Q' j).heightVector (rationalPoints.map J.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g')
    (hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q' j).heightVector x))
    {Z₁ : Residual s v} {U₁ : L.inherited.At Z₁} (j₁ : U₁.Inclusion U)
    (hj : ∀ x, rationalPoints.map j₁.j x = rationalPoints.map J.l x)
    (hc : Y₀.f.Restricts L.inherited.f (j₁.trans i).sub (j₁.trans i).j)
    (hn : ∀ x, J.L.Fixes v₀ x → Y.C.Fixes v₀ (rationalPoints.map J.l x))
    {nc : ℕ} {a' : Fin nc → CellMotion s t₀ v}
    {r : ∀ c, Inherited.Representative (j₁.trans i) (a' c)} (hC : J₂.Cells (j₁.trans i) r)
    {s₂ : Fin nc → Transport (a j).levi k} (L₂ : ∀ c, J₂.Slice (s₂ c) (a' c).target d)
    [∀ c q, Finite (s.grade (a' c).target q)] [∀ c, Finite ((s₂ c).grade (a' c).target d)]
    {w : Fin nc → D.X →ₗ[ℤ] ℤ} {cc : Fin nc → ℕ}
    (M : ∀ c, J₂.RadicalMeasure (r c).moved (w c) d (cc c))
    (hw₀ : ∀ c, ∀ x : (a j).levi, w c (D.datum.root x) = 0)
    (Φ : Fin nc → t.flat e (a j).levi → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
    (hΦ : ∀ c, Φ c = (Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T)
      ((a j).kernel t e) ψ (rationalPoints.map J.l (r c).n) (j₁.trans i).transport) :
    L.innerTerm z hz m₀ Q' U i ψ j =
      ∑ c, (((r c).moved.volume / J₂.leviMass U₁ (r c).n : ℝ) : ℂ) *
        (L₂ c).integral z hz₂ mL (r c).moved (r c).inclusion (fun H σ' =>
          s.radicalTest (s₂ c) J₂.sub (w c) (a' c).target d (cc c)
            (Φ c (L.restriction.liftFlat H) (((a' c).outerMove d).toEquiv.symm.permCongr σ') ∘
              ((a' c).move d).symm)) := by
  refine L.innerTerm_eq_sum_cells z hz Q' hr hcl m₀ U i ψ j hreg J₂ hz₂ mL hm du hw hq hp j₁ hj
    hc hC L₂ M hw₀ _ fun c g => ?_
  have hint : rationalPoints.map J.l (r c).n ∈ Y.base.model.integralPoints :=
    (Y.base.points _).mpr (hn _ ((L.points _).mp (r c).integral))
  have hH' : (Q' j).heightVector
      (rationalPoints.map J.l (r c).n * (j₁.map ((r c).base g)).val) =
      (Q' j).heightVector (rationalPoints.map J.l g.val) := by
    have h1 : (j₁.map ((r c).base g)).val = rationalPoints.map J.l ((r c).base g).val :=
      hj _
    rw [h1, ← map_mul, ← (r c).base_mul g, map_mul, (Q' j).heightVector_mul_integral _ hint]
  have hH : L.restriction.liftFlat (J₂.heightVector g.val) = (Q' j).heightVector
      (rationalPoints.map J.l (r c).n * (j₁.map ((r c).base g)).val) := by
    apply Subtype.ext
    rw [hH']
    exact (hv g.val).symm
  have hσ : ((a' c).outerMove d).toEquiv.symm.permCongr ((r c).inclusion.action d g) =
      (j₁.trans i).action d ((r c).base g) := by
    refine Equiv.ext fun z => ?_
    rw [Equiv.permCongr_apply, Equiv.symm_symm]
    change ((a' c).outerMove d).symm ((r c).inclusion.action d g ((a' c).outerMove d z)) = _
    rw [(r c).outer_action (j₁.trans i) ((r c).base g) g ((r c).base_mul g) d z]
    exact AddEquiv.symm_apply_apply _ _
  rw [hH, hσ, hΦ c]

end Slice

namespace Slice

variable {J : Y.Parabolic T q} (L : J.Slice s v d)
  {b : ℕ} {a : Fin b → InnerFace S T q} (Q' : ∀ j, Y.Parabolic (a j).levi (a j).roots)

/-- **The cell decomposition of an inner face term on every regular orbit** (Waldspurger 2009,
§5.3, proof of Lemme 5.1, (3)–(9)). The data of `innerTerm_eq_sum_slices` other than the orbit
are fixed; then on every orbit regular for `R`, with the stabilizer bound `hz` and an orbit
measure `m₀`, the inner term of the face `j` is `∑ c, κ c * (L₂ c).integral … (ψ₂ c)` for the
given coefficients `κ` and tests `ψ₂` of that theorem, with the stabilizer bound of `J₂` from
`centralizer_le` and the orbit measure of `exists_orbitMeasure`. -/
theorem exists_sum_slices (hr : RadicalIntegralStatement.{i,x,y,r,u}) (U : Y.At Z)
    (i : U.Inclusion U₀) (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
    (j : Fin b) (hT : T ⊆ R)
    {q₂ : Set D.I} (J₂ : L.inherited.Parabolic (a j).levi q₂)
    (hw : ∀ g, (Q' j).faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g)
    (hv : ∀ g : rationalPoints J.L.G,
      ((Q' j).heightVector (rationalPoints.map J.l g) : V) = (J₂.heightVector g : V))
    (hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q' j).heightVector (rationalPoints.map J.l p * g) -
          (Q' j).heightVector (rationalPoints.map J.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g')
    (hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q' j).heightVector x))
    {Z₁ : Residual s v} {U₁ : L.inherited.At Z₁} (j₁ : U₁.Inclusion U)
    (hj : ∀ x, rationalPoints.map j₁.j x = rationalPoints.map J.l x)
    (hc : Y₀.f.Restricts L.inherited.f (j₁.trans i).sub (j₁.trans i).j)
    (hn : ∀ x, J.L.Fixes v₀ x → Y.C.Fixes v₀ (rationalPoints.map J.l x))
    {nc : ℕ} {a' : Fin nc → CellMotion s t₀ v}
    {r : ∀ c, Inherited.Representative (j₁.trans i) (a' c)} (hC : J₂.Cells (j₁.trans i) r)
    {s₂ : Fin nc → Transport (a j).levi k} (L₂ : ∀ c, J₂.Slice (s₂ c) (a' c).target d)
    [∀ c q, Finite (s.grade (a' c).target q)] [∀ c, Finite ((s₂ c).grade (a' c).target d)]
    {w : Fin nc → D.X →ₗ[ℤ] ℤ} {cc : Fin nc → ℕ}
    (M : ∀ c, J₂.RadicalMeasure (r c).moved (w c) d (cc c))
    (hw₀ : ∀ c, ∀ x : (a j).levi, w c (D.datum.root x) = 0)
    (Φ : Fin nc → t.flat e (a j).levi → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
    (hΦ : ∀ c, Φ c = (Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T)
      ((a j).kernel t e) ψ (rationalPoints.map J.l (r c).n) (j₁.trans i).transport)
    (κ : Fin nc → ℂ)
    (hκ : κ = fun c => (((r c).moved.volume / J₂.leviMass U₁ (r c).n : ℝ) : ℂ))
    (ψ₂ : ∀ c, s.flat e (a j).levi → Equiv.Perm (t₀.grade (a' c).target d) →
      (s₂ c).grade (a' c).target d → ℂ)
    (hψ₂ : ψ₂ = fun c H σ' => s.radicalTest (s₂ c) J₂.sub (w c) (a' c).target d (cc c)
      (Φ c (L.restriction.liftFlat H) (((a' c).outerMove d).toEquiv.symm.permCongr σ') ∘
        ((a' c).move d).symm)) :
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
    ∀ (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
      (m₀ : OrbitMeasure J.model (J.point z)),
    ∃ (hz₂ : ∀ _ : Fin nc, J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
      (m₂ : ∀ _ : Fin nc, OrbitMeasure J₂.model (J₂.point z)),
      L.innerTerm z hz m₀ Q' U i ψ j =
        ∑ c, κ c * (L₂ c).integral z (hz₂ c) (m₂ c) (r c).moved (r c).inclusion (ψ₂ c) := by
  subst hκ hψ₂
  intro z hzR hz m₀
  obtain ⟨mL, hm⟩ := J₂.exists_orbitMeasure z hz m₀
  obtain ⟨du, hdu⟩ := J₂.exists_unipotentHaar
  exact ⟨fun _ => J₂.centralizer_le z hz, fun _ => mL,
    L.innerTerm_eq_sum_slices z hz Q' hr (closed_orbit J hzR) m₀ U i ψ j (regularIn_mono hzR hT)
      J₂ (J₂.centralizer_le z hz) mL hm du hw hv hq hp j₁ hj hc hn hC L₂ M hw₀ Φ hΦ⟩

end Slice

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet

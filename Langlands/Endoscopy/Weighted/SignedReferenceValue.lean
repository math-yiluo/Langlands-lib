import Langlands.Endoscopy.Weighted.RowReflectionTest

/-! # Removing the auxiliary tori on the reference subgroup -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction
open Principal RootSigns groupCohomology

variable {G Γ : Type} [Group G] [Group Γ] {I A B F U V K T W H : Type*} [CommGroup A]
  [CommGroup B] [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup K] [CommGroup T]
  [CommGroup W] [CommGroup H] [Fintype I]
  {s : RootSigns G I} {a : G →* MulAut K} {Y : TorusComplex G U V}
  (P : SignedAction Γ s) (r : s.Coordinates a Y)

include P in
theorem inversion (g : Γ) (u : I → K) : r.inversion (P.j g) u = 1 := by
  simp [RootSigns.Coordinates.inversion,P.preserves]

include P in
omit [Fintype I] in
theorem right (g : Γ) (v : V) : r.right (P.j g) v = 1 := by
  funext i
  simp [RootSigns.Coordinates.right,P.preserves]

/-- Include the base coordinates by setting all auxiliary values to one. -/
def includeBase : (restrict P.j Y).Map (restrict P.j r.common.full) where
  f₀ := (MonoidHom.id _).prod 1
  f₁ := (MonoidHom.id _).prod 1
  eq₀ g u := by
    change (Y.act₀ (P.j g) u, (1 : I → K)) =
      (Y.act₀ (P.j g) u * r.left (P.j g) 1,s.act a (P.j g) 1)
    rw [map_one,map_one,mul_one]
  eq₁ g v := by
    change (Y.act₁ (P.j g) v, (1 : I → K)) =
      (Y.act₁ (P.j g) v,s.act a (P.j g) 1 * r.right (P.j g) v)
    rw [map_one,P.right r,one_mul]
  comm _ := rfl
  regular _ _ := trivial

/-- On the reference subgroup forgetting the auxiliary part is also a map. -/
def projectBase : (restrict P.j r.common.full).Map (restrict P.j Y) where
  f₀ := MonoidHom.fst _ _
  f₁ := MonoidHom.fst _ _
  eq₀ g u := by
    change Y.act₀ (P.j g) u.1 * (r.inversion (P.j g) (s.act a (P.j g) u.2))⁻¹ = _
    rw [P.inversion r,inv_one,mul_one]
    rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ _ := trivial

variable (v : V) (f : I → K → K) (y : G → U)

theorem include_raw : (P.includeBase r).push (pull P.j (y,v)) = pull P.j (r.correctedFill v f y) := by
  refine Prod.ext (funext fun g => Prod.ext ?_ ?_) rfl
  · change y (P.j g) = r.inversion (P.j g) (fun i => f i (r.root i v)) * y (P.j g)
    rw [P.inversion r,one_mul]
  · exact (P.right r g v).symm

theorem project_raw : (P.projectBase r).push (pull P.j (r.correctedFill v f y)) = pull P.j (y,v) := by
  refine Prod.ext (funext fun g => ?_) rfl
  change r.inversion (P.j g) (fun i => f i (r.root i v)) * y (P.j g) = y (P.j g)
  rw [P.inversion r,one_mul]

theorem raw_cycle (hx : r.common.full.IsCycle (r.correctedFill v f y)) :
    (restrict P.j Y).IsCycle (pull P.j (y,v)) := by
  rw [← P.project_raw r v f y]
  exact (P.projectBase r).cycle (cycle P.j hx)

variable {M : Type} [CommGroup M] [MulDistribMulAction G M] [MulDistribMulAction Γ M]
  {r} {w : F →* K} {L : TorusComplex G A B} {b : G →* MulAut F} {t : s.Coordinates b L}
  {p : L.Map Y} {e : Exponential t r p w} {X : TorusComplex G T W} {c : G →* MulAut H}
  {m : s.Coordinates c X} {E : TorusLogCup X p M} {χ : w.ker →* H →* M}
  (D : e.Duality m E χ) (hj : ∀ g (u : M), P.j g • u = g • u)

/-- Inclusion on the geometric side is adjoint to projection on the
dual side. The lift of the latter on logarithms is the same projection. -/
def adjoint : TorusLogCup.Adjoint (evaluation E P.j hj) (evaluation D.cup P.j hj)
    (P.includeBase m) (P.projectBase r) where
  log := P.projectBase t
  exp₀ _ := rfl
  exp₁ _ := rfl
  left x y he u := by
    have h : x = Exponential.base y := Subtype.ext he
    rw [h]
    exact (D.left_base y u).symm
  right x y he v := by
    have h : x = Exponential.base y := Subtype.ext he
    rw [h]
    change E.right (Exponential.base y) v = E.right (Exponential.base y) v /
      ∏ i, χ (Exponential.extra y i) ((1 : I → H) i)
    simp

/-- Only the uncorrected cochains and original points contribute to the
restricted value. The raw inputs need only be cycles after restriction. -/
theorem reference (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    (hw : Function.Surjective w) (ι : H2 (Rep.ofMulDistribMulAction Γ M) →+ Additive ℂˣ)
    (u : W) (f₀ : I → H → H) (x : G → T)
    (hx : m.common.full.IsCycle (m.correctedFill u f₀ x))
    (hy : r.common.full.IsCycle (r.correctedFill v f y)) :
    value D.cup (e.surj₀ h₀ hw) (e.surj₁ h₁ hw) ι P.j hj
      (m.correctedFill u f₀ x) (r.correctedFill v f y) = value E h₀ h₁ ι P.j hj (x,u) (y,v) := by
  have he := (P.adjoint D hj).natural h₀ h₁ (e.surj₀ h₀ hw) (e.surj₁ h₁ hw) ι
    _ _ (P.raw_cycle m u f₀ x hx) (cycle P.j hy)
  rw [P.include_raw m u f₀ x,P.project_raw r v f y] at he
  exact he.symm

end Langlands.Endoscopy.Weighted.WeylCup.SignedAction

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p}
  {H₀ H₁ : Type*} [Group H₀] [Group H₁] [MulDistribMulAction W H₀] [MulDistribMulAction W H₁]
  {ρ : H₀ →* H₁} {Z₀ : WeilTorus Y ρ}
  (b : R.CorootSystem hp reg Q q.s Z₀.representative)

variable (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y Z₀.representative) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  [CharZero Ω] (ε : rationalPoints S.toGrp)
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  (A₁ : Normalizers T₁) {J₃ J₄ : Type*} [Group J₃] [Group J₄] [MulDistribMulAction Λ J₃]
  (π₂ : J₃ →* J₄)


variable {Dg ε t l χ i A₁ π₂}
  (x : Dg.GeometricWords ε t l χ i A₁) (z : Dg.DualWords ε π₂)

open SignedAction.Words RootSigns Adjacent

variable {A₂ B₂ F₂ : Type*} {M₂ : Type} [CommGroup A₂] [CommGroup B₂] [CommGroup F₂] [CommGroup M₂]
  [MulDistribMulAction Λ M₂] {Z₂ : TorusComplex Λ A₂ B₂} {p₂ : Z₂.Map Z'}
  {b₂ : Λ →* MulAut F₂} {t₂ : a.orientation.signs.Coordinates b₂ Z₂} {w₂ : F₂ →* ℂˣ}
  {e₂ : Exponential t₂ c'.coordinates p₂ w₂} {E₂ : TorusLogCup Z p₂ M₂}
  {χ₂ : w₂.ker →* Ωˣ →* M₂}

variable {x z} [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
  (hv : r.HasValues ε t.ν) (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)
  (B₀ : ReferenceCup e₂ E₂ c χ₂)

open groupCohomology

variable [IsAlgClosed Ω] [MulDistribMulAction W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction W M₂) →+ Additive ℂˣ)
  (base : ∀ g (n : M₂), L.j g • n = g • n) (fixed : ∀ k (n : M₂), L.ρ k • n = n)
  (blocks : ∀ k, ∃ d : Direction x z (L.ρ (L.cs.simple k)), Blocks d t₂ E₂ w₂)

/-- Evaluation after all reflection tests, at the reference action. -/
theorem ReferenceCup.raw :
    (B₀.signed hb ha hv hd ι₂ base fixed blocks).model.reference =
      WeylCup.value E₂ B₀.surj₀ B₀.surj₁ ι₂ L.j base (x.word.y,x.v) (z.word.y,z.v) :=
  L.reference z.v (fun j => WeilInversion.argument (Dg.rows ε j).multiple) z.word.y
    B₀.duality base B₀.surj₀ B₀.surj₁ B₀.scalar ι₂ x.v (fun j => (Dg.rows ε j).argument)
    x.word.y (x.input z hb ha hv hd).cycle (z.input x hb ha hv hd).cycle

variable [CharZero K] [IsTopologicalGroup W] [IsTopologicalGroup U']
  (d₀ : q.WeilLift p (q.gauges b))
  (hw : WeilExpansion (b := b) (u := u) z.words d₀)
  (had : q.AdaptedData ε) (hg : t.r = b.special q.a)
  (hl : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ))

include hw had hg hl in
/-- Express the relative constant through the two uncorrected words. -/
theorem ReferenceCup.relative_raw
    {B₃ : Dg.Logarithms (B₀.signed hb ha hv hd ι₂ base fixed blocks)}
    {hY : ∀ f, Y.regular f ↔ Continuous f}
    (E₀ : Dg.Pairings (B₀.signed hb ha hv hd ι₂ base fixed blocks) d₀ B₃ hY)
    (hc : Continuous p) (hs : q.AllSigns ε) (ht : IsLocallyConstant t.v)
    (hasym : ∀ j, ¬R.Symmetric j → ∀ y, y ≠ 0 → q.χ j y = 1) :
    q.relativeConstant Q t Z₀ l ε i.j =
      ((WeylCup.value E₂ B₀.surj₀ B₀.surj₁ ι₂ L.j base (x.word.y,x.v) (z.word.y,z.v))⁻¹ : ℂˣ) := by
  rw [B₀.relative hb ha hv hd ι₂ base fixed blocks d₀ hw had hg hl E₀ hc hs ht hasym,
    B₀.raw hb ha hv hd ι₂ base fixed blocks]

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

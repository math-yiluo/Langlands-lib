import Langlands.Endoscopy.Weighted.DiagramReflectionRows

/-! # Returning the exceptional comparisons to the original chamber -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal RootSigns Adjacent

variable {G I A B Q F U V P K T W D H M : Type*} [Group G] [CommGroup A] [CommGroup B]
  [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup K] [CommGroup T] [CommGroup W]
  [CommGroup H] [CommGroup M] [Fintype I] [MulDistribMulAction G M]
  [CommGroup Q] [CommGroup P] [CommGroup D]
  {w : F →* K} {L : TorusComplex G A B} {Y : TorusComplex G U V} {s : RootSigns G I}
  {b : G →* MulAut F} {a : G →* MulAut K} {t : s.Coordinates b L} {r : s.Coordinates a Y}
  {p : L.Map Y} {e : Exponential t r p w} {X : TorusComplex G T W} {c : G →* MulAut H}
  {m : s.Coordinates c X} {E : TorusLogCup X p M} {χ : w.ker →* H →* M}
  {i : I} {h : G} {J : Adjacent A Q} {N : Adjacent B Q}
  {R : Adjacent U P} {S : Adjacent V P} {R₀ : Adjacent T D} {S₀ : Adjacent W D}
  {x x' : (G → T × (I → H)) × (W × (I → H))} {z z' : (G → U × (I → K)) × (V × (I → K))}
  {l : I → Bool}

/-- Separate choices of representatives, with the same positive directions. -/
structure ChamberPair (m : s.Coordinates c X) (r : s.Coordinates a Y) (l : I → Bool)
    (x x' : (G → T × (I → H)) × (W × (I → H)))
    (z z' : (G → U × (I → K)) × (V × (I → K))) : Prop where
  geom : InChamber m l x x'
  dual : InChamber r l z z'
  original₀ : m.common.full.IsCycle x
  original₁ : r.common.full.IsCycle z
  changed₀ : (m.reorient l).common.full.regular x'.1
  changed₁ : (r.reorient l).common.full.regular z'.1
  shift₀ : ∀ u, m.common.full.regular (x * m.common.full.boundary u).1
  shift₁ : ∀ u, r.common.full.regular (z * r.common.full.boundary u).1
  cubes : ∀ u, r.common.full.regular ((z * r.common.full.boundary u) ^ 3).1

private theorem trivial_shift (X : TorusComplex G T W) (x : (G → T) × W) :
    x * X.boundary 1 = x := by
  have he : X.boundary 1 = 1 := Prod.ext (funext fun g => by simp [TorusComplex.boundary]) (map_one _)
  rw [he,mul_one]

namespace ChamberPair
variable (B₀ : ChamberPair m r l x x' z z') (C : e.Duality m E χ)
include B₀

/-- After a positive geometric adjustment only the dual corner value is
needed. The original representatives need no prescribed boundary. -/
theorem period (D₀ : SliceAction R₀ S₀ (m.reorient l) h i)
    (hT : ∀ u : T, ∃ v, v ^ 2 = u) (hW : ∀ u : W, ∃ v, v ^ 2 = u)
    (hH : ∀ u : H, ∃ v, v ^ 2 = u)
    {d : F →* Q} {δ : K →* P} {f : Q →* P}
    (D₁ : J.CornerAction (t.reorient l) h i d) (h₀ : J.Map R p.f₀ f)
    (hf : Function.Surjective f) (hw : Function.Surjective w) (hd : ∀ u, f (d u) = δ (w u))
    (α : w.ker → D →* M)
    (hα : ∀ (u : p.f₀.ker) (y : w.ker), u.val = J.a (d y.val) →
      ∀ v, E.right u v = α y (S₀.α v))
    (hx : ∃ u : T, Supported R₀ S₀ i (m.reorient l).common.full h
      (x' * (m.reorient l).common.full.boundary (u,1)))
    {k : K} (hk : k ^ 2 = 1) (hz : R.CornerValue i δ k (z'.1 h)) : ReflectionTest C.cup h x z := by
  obtain ⟨u,hu⟩ := hx
  apply B₀.geom.reflection B₀.dual C h B₀.shift₀ B₀.shift₁ B₀.cubes
  refine ⟨(u,1),1,hu.cycle,?_⟩
  rw [trivial_shift]
  exact ⟨B₀.dual.cycle B₀.original₁ B₀.changed₁,
    (C.reorient l).period hu D₀ hT hW hH D₁ h₀ hf hw hd hk hz α hα⟩

/-- In the other orientation the geometric corner is evaluated on
logarithmic point periods after the positive dual adjustment. -/
theorem cube (D₁ : SliceAction R S (r.reorient l) h i) (D₂ : SliceAction J N (t.reorient l) h i)
    (hr : ∀ u : U, (r.reorient l).common.full.regular
      ((z' * (r.reorient l).common.full.boundary (u,1)) ^ 3).1)
    (f : Q →* P) (h₀ : J.Map R p.f₀ f) (h₁ : N.Map S p.f₁ f)
    (he₀ : Function.Surjective p.f₀) (he₁ : Function.Surjective p.f₁)
    (hw : Function.Surjective w) (ψ : Q → D →* M) (hψ : ψ 1 = 1)
    (hα : ∀ v y, E.left v (R₀.a y) = ψ (N.α v.val) y)
    (hβ : ∀ v y, E.left v (R₀.b y) = ψ (N.β v.val) y)
    {δ₀ : H →* D} {k : H} (hx : R₀.CornerValue i δ₀ k (x'.1 h))
    (hz : ∃ u : U, Supported R S i (r.reorient l).common.full h
      (z' * (r.reorient l).common.full.boundary (u,1))) : ReflectionTest C.cup h x z := by
  obtain ⟨u,hu⟩ := hz
  apply B₀.geom.reflection B₀.dual C h B₀.shift₀ B₀.shift₁ B₀.cubes
  refine ⟨1,(u,1),?_⟩
  rw [trivial_shift]
  exact ⟨B₀.geom.cycle B₀.original₀ B₀.changed₀,hu.cycle,
    (C.reorient l).cube hu D₁ D₂ (hr u) f h₀ h₁ he₀ he₁ hw ψ hψ hα hβ hx⟩

end ChamberPair
end Langlands.Endoscopy.Weighted.WeylCup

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
variable [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
  (hv : r.HasValues ε t.ν) (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)

omit [Fintype D.I] in
/-- The three sign cases on the actual points transported by the words. -/
theorem GeometricWords.reflectionCase (hv : r.HasValues ε t.ν) (j : a.Pos) :
    (Dg.rows ε j).ReflectionCase (c.coordinates.root j x.v) (c'.coordinates.root j z.v) ↔
      ∃ ψ, (Dg.rowOrbit j).First (R.point ε) q.s ψ :=
  Dg.reflectionCase ε t.ν hv Z₀.cycle x.v x.shift x.change z.v z.shift z.change j

/-- The two chamber changes use the labels and arguments already
present in the placed signed inputs. -/
theorem GeometricWords.chamberPair (b₀ : a.Pos → Bool)
    (hreg : ∀ y, Z.regular y) (hreg' : ∀ y, Z'.regular y) :
    ChamberPair c.coordinates c'.coordinates b₀ (x.input z hb ha hv hd).fill
      (x.word.changed b₀ (fun j => (Dg.rows ε j).argument)) (z.input x hb ha hv hd).fill
      (z.word.changed b₀ (fun j => WeilInversion.argument (Dg.rows ε j).multiple)) := by
  refine ⟨?_,?_,(x.input z hb ha hv hd).cycle,(z.input x hb ha hv hd).cycle,
    ⟨hreg _,trivial⟩,⟨hreg' _,trivial⟩,fun _ => ⟨hreg _,trivial⟩,
    fun _ => ⟨hreg' _,trivial⟩,fun _ => ⟨hreg' _,trivial⟩⟩
  · refine x.word.chamber b₀ (fun j => (Dg.rows ε j).argument) ?_
      (fun j => (Dg.rows ε j).argument_ratio _) x.regular
    intro g j y
    rw [x.invariant z hb ha hv hd]
    obtain ⟨σ,hσ⟩ := hd g
    exact (Dg.rows ε j).map_argument _ σ hσ y
  · refine z.word.chamber b₀ (fun j => WeilInversion.argument (Dg.rows ε j).multiple) ?_
      (fun j => (Dg.rows ε j).dual_ratio _) z.regular
    intro g j y
    rw [x.invariant z hb ha hv hd]
    rfl

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

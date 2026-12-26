import Langlands.Endoscopy.Weighted.SignedCupChange
import Langlands.Endoscopy.Weighted.AdjacentCornerPeriod

/-! # Evaluating the two exceptional cases with the signed cup -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns.Exponential.Duality
open Principal TorusLogarithm WeylCup WeylCup.Adjacent

variable {G I A B Q F U V P K T W D H M : Type*} [Group G] [CommGroup A] [CommGroup B]
  [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup K] [CommGroup T] [CommGroup W]
  [CommGroup H] [CommGroup M] [Fintype I] [MulDistribMulAction G M]
  [CommGroup Q] [CommGroup P] [CommGroup D]
  {w : F →* K} {L : TorusComplex G A B} {Y : TorusComplex G U V} {s : RootSigns G I}
  {b : G →* MulAut F} {a : G →* MulAut K} {t : s.Coordinates b L} {r : s.Coordinates a Y}
  {p : L.Map Y} {e : Exponential t r p w} {X : TorusComplex G T W} {c : G →* MulAut H}
  {m : s.Coordinates c X} {E : TorusLogCup X p M} {χ : w.ker →* H →* M}
  (C : e.Duality m E χ) {i : I} {h : G} {J : Adjacent A Q} {N : Adjacent B Q}
  {R : Adjacent U P} {S : Adjacent V P} {R₀ : Adjacent T D} {S₀ : Adjacent W D}
  {x : (G → T × (I → H)) × (W × (I → H))} {z : (G → U × (I → K)) × (V × (I → K))}

/-- Evaluate a scalar period with the inverse sign. The default is used
only to define a function on the ambient logarithms. -/
def inverseCharacter (χ : w.ker →* H →* M) (y : F) : H →* M := by
  classical
  exact if h : y ∈ w.ker then (χ ⟨y,h⟩)⁻¹ else 1

theorem inverseCharacter_period (y : w.ker) : inverseCharacter χ y.val = (χ y)⁻¹ := by
  simp [inverseCharacter,y.property]

theorem left_entry (v : e.full.f₁.ker) (i : I) (u : H) :
    C.cup.left v (1,entry i u) = inverseCharacter χ (v.val.2 i) u := by
  classical
  rw [show inverseCharacter χ (v.val.2 i) = (χ (extra v i))⁻¹ from
    inverseCharacter_period (χ := χ) (extra v i)]
  change E.left (base v) 1 / (∏ j, χ (extra v j) (entry i u j)) = _
  rw [Finset.prod_eq_single i]
  · simp [entry]
  · intro j _ hj
    simp [entry,hj]
  · simp

theorem left_base (v : e.full.f₁.ker) (u : T) : C.cup.left v (u,1) = E.left (base v) u := by
  change E.left (base v) u / (∏ j, χ (extra v j) ((1 : I → H) j)) = _
  simp

/-- Evaluate the negative geometric corner using only the original
simple-coroot evaluation rules and the scalar character. -/
def cornerEvaluation (i : I) (ψ : Q → D →* M) (hψ : ψ 1 = 1)
    (hα : ∀ v y, E.left v (R₀.a y) = ψ (N.α v.val) y)
    (hβ : ∀ v y, E.left v (R₀.b y) = ψ (N.β v.val) y) : CornerEvaluation R₀ N i C.cup where
  α := ψ
  β := ψ
  aux := inverseCharacter χ
  α_one := hψ
  β_one := hψ
  aux_one := by simpa using (inverseCharacter_period (χ := χ) 1)
  first v u := (C.left_base v _).trans (hα (base v) u)
  second v u := (C.left_base v _).trans (hβ (base v) u)
  auxiliary v u := C.left_entry v i u

/-- The dual positive side uses the cube test. -/
theorem cube (hz : Supported R S i r.common.full h z)
    (D₁ : SliceAction R S r h i) (D₂ : SliceAction J N t h i)
    (hr : r.common.full.regular (z ^ 3).1)
    (f : Q →* P) (h₀ : J.Map R p.f₀ f) (h₁ : N.Map S p.f₁ f)
    (he₀ : Function.Surjective p.f₀) (he₁ : Function.Surjective p.f₁)
    (hw : Function.Surjective w) (ψ : Q → D →* M) (hψ : ψ 1 = 1)
    (hα : ∀ v y, E.left v (R₀.a y) = ψ (N.α v.val) y)
    (hβ : ∀ v y, E.left v (R₀.b y) = ψ (N.β v.val) y)
    {δ₀ : H →* D} {k : H} (hx : R₀.CornerValue i δ₀ k (x.1 h)) : DescentTest C.cup h x z :=
  hz.cornerCube D₁ D₂ hr p.f₀ p.f₁ (aux I w) w f h₀ h₁ he₀ he₁ hw (fun _ _ => rfl)
    rfl rfl (C.cornerEvaluation i ψ hψ hα hβ) hx

variable {d : F →* Q} {δ : K →* P} {f : Q →* P}

/-- Restrict the signed exponential to the indicated coroot tuples. -/
def cornerExp (e : Exponential t r p w) (h₀ : J.Map R p.f₀ f)
    (hf : Function.Surjective f) (hw : Function.Surjective w) (hd : ∀ u, f (d u) = δ (w u)) :
    CornerExp J R e.full d δ where
  e := p.f₀
  q := aux I w
  f := f
  w := w
  pair := h₀
  aux _ _ := rfl
  prod := rfl
  diag := hd
  roots := hf
  scalars := hw

theorem right_entry (u : e.full.f₀.ker) (j : I) (y : w.ker)
    (hu : u.val = (1,entry j y.val)) (v : W × (I → H)) :
    C.cup.right u v = (χ y)⁻¹ (v.2 j) := by
  classical
  have hb : base u = 1 := Subtype.ext (congrArg Prod.fst hu)
  have he : extra u j = y := by
    apply Subtype.ext
    change u.val.2 j = y.val
    simp [hu,entry]
  change E.right (base u) v.1 / (∏ i, χ (extra u i) (v.2 i)) = _
  rw [hb,Finset.prod_eq_single j]
  · simp [he]
  · intro i _ hi
    have h : extra u i = 1 := by
      apply Subtype.ext
      change u.val.2 i = 1
      simp [hu,entry,hi]
    simp [h]
  · simp

theorem right_base (u : e.full.f₀.ker) (hu : u.val.2 = 1) (v : W × (I → H)) :
    C.cup.right u v = E.right (base u) v.1 := by
  have he (i : I) : extra u i = 1 := Subtype.ext (congrFun hu i)
  change E.right (base u) v.1 / (∏ i, χ (extra u i) (v.2 i)) = _
  simp [he]

/-- The geometric positive side uses the period test. -/
theorem period (hx : Supported R₀ S₀ i m.common.full h x)
    (D₀ : SliceAction R₀ S₀ m h i)
    (hT : ∀ u : T, ∃ v, v ^ 2 = u) (hW : ∀ u : W, ∃ v, v ^ 2 = u)
    (hH : ∀ u : H, ∃ v, v ^ 2 = u)
    (D₁ : J.CornerAction t h i d) (h₀ : J.Map R p.f₀ f)
    (hf : Function.Surjective f) (hw : Function.Surjective w) (hd : ∀ u, f (d u) = δ (w u))
    {k : K} (hk : k ^ 2 = 1) (hz : R.CornerValue i δ k (z.1 h))
    (α : w.ker → D →* M)
    (hα : ∀ (u : p.f₀.ker) (y : w.ker), u.val = J.a (d y.val) →
      ∀ v, E.right u v = α y (S₀.α v)) : DescentTest C.cup h x z := by
  let q := cornerExp e h₀ hf hw hd
  refine hx.cornerPeriod D₀ C.cup hT hW hH D₁ q hk hz α (fun y => (χ y)⁻¹) ?_ ?_
  · intro y v
    exact (C.right_base (q.first y) rfl v).trans (hα _ y rfl v.1)
  · intro y v
    exact C.right_entry (q.auxiliary i y) i y rfl v

end Langlands.Endoscopy.Weighted.RootSigns.Exponential.Duality

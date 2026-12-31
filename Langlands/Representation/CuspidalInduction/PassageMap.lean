import Langlands.Representation.CuspidalInduction.Passage
/-! Canonical section and retraction for restriction to a subgroup. -/
noncomputable section
namespace CuspidalInduction.Passage
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G J L H : Type u} [Group G] [Group J] [Group L] [Group H]
    [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace L] [TopologicalSpace H]
    [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space G] [TotallyDisconnectedSpace G] [T2Space J] [TotallyDisconnectedSpace J]
    {ι : L →* G} {ι₂ : H →* J} (D : Parahoric.Pair ι) (E : Parahoric.Pair ι₂)
    (hG : InvertibleProOrder κ G) (hJ : InvertibleProOrder κ J)
    (j : J →* G) (hj : Continuous j) (N : S κ G)

def forward (q : E.V.map j ≤ D.V) :
    (res D hG).obj N →ₗ[κ] (res E hJ).obj (small j hj N) :=
  (identify E hG hJ j hj N).symm.toLinearMap.comp (Small.alpha D hG N (E.U.map j) _ q)

theorem forward_val (q : E.V.map j ≤ D.V) (x : (res D hG).obj N) :
    realize E hJ j hj N (forward D E hG hJ j hj N q x) = (Small.alpha D hG N (E.U.map j) _ q x).val := by
  rw [← encoded]
  exact congrArg (fun z : image E hG j N => z.val)
    ((identify E hG hJ j hj N).apply_symm_apply (Small.alpha D hG N _ _ q x))

theorem formula (q : E.V.map j ≤ D.V) (x : (res D hG).obj N) :
    realize E hJ j hj N (forward D E hG hJ j hj N q x) =
      avg hG N (E.U.map j) (avg hG N D.V x.val) := forward_val D E hG hJ j hj N q x

theorem map_forward (q : E.V.map j ≤ D.V) (M : S κ G) (f : N ⟶ M) (x : (res D hG).obj N) :
    hom ((res E hJ).map ((pull j hj).map f)) (forward D E hG hJ j hj N q x) =
      forward D E hG hJ j hj M q (hom ((res D hG).map f) x) := by
  apply inj_realize E hJ j hj
  rw [realize_map,forward_val,forward_val]
  exact Small.alpha_natural D hG N (E.U.map j) _ q f x

omit [T2Space G] [TotallyDisconnectedSpace G] [T2Space J] [TotallyDisconnectedSpace J] [TopologicalSpace G] [TopologicalSpace L] [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup J] [CompactSpace J] in
theorem commute (l : H →* L) (comm : ∀ h, j (ι₂ h) = ι (l h)) (h : H) :
    ι (l h) ∈ Subgroup.normalizer (E.U.map j : Set G) := by
  rw [← comm]
  exact Subgroup.le_normalizer_map j ⟨ι₂ h,E.normU h,rfl⟩

theorem linear_forward (q : E.V.map j ≤ D.V)
    (l : H →* L) (comm : ∀ h, j (ι₂ h) = ι (l h)) (h : H) (x : (res D hG).obj N) :
    forward D E hG hJ j hj N q (((res D hG).obj N).representation (l h) x) =
      ((res E hJ).obj (small j hj N)).representation h (forward D E hG hJ j hj N q x) := by
  apply inj_realize E hJ j hj
  rw [forward_val,realize_act,forward_val,comm]
  exact Small.alpha_equivariant D hG N _ _ q (l h) (commute E j l comm h) x

variable (pD : D.IsProduct)

def backward : (res E hJ).obj (small j hj N) →ₗ[κ] (res D hG).obj N :=
  (Small.retraction D hG N (E.U.map j) (E.V.map j) pD).comp (identify E hG hJ j hj N).toLinearMap

theorem split (p : E.U.map j ≤ D.U) (q : E.V.map j ≤ D.V) :
    Function.LeftInverse (backward D E hG hJ j hj N pD) (forward D E hG hJ j hj N q) := by
  intro x
  change Small.retraction D hG N _ _ pD (identify E hG hJ j hj N ((identify E hG hJ j hj N).symm
    (Small.alpha D hG N _ _ q x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact Small.split D hG N _ _ pD p q x

theorem map_backward (M : S κ G) (f : N ⟶ M) (x : (res E hJ).obj (small j hj N)) :
    hom ((res D hG).map f) (backward D E hG hJ j hj N pD x) =
      backward D E hG hJ j hj M pD (hom ((res E hJ).map ((pull j hj).map f)) x) := by
  refine Small.retract_natural D hG N _ _ pD f (identify E hG hJ j hj N x)
    (identify E hG hJ j hj M (hom ((res E hJ).map ((pull j hj).map f)) x)) ?_
  rw [encoded,encoded,realize_map]

theorem linear_backward (l : H →* L) (comm : ∀ h, j (ι₂ h) = ι (l h)) (h : H)
    (x : (res E hJ).obj (small j hj N)) :
    ((res D hG).obj N).representation (l h) (backward D E hG hJ j hj N pD x) =
      backward D E hG hJ j hj N pD (((res E hJ).obj (small j hj N)).representation h x) := by
  refine Small.retract_equivariant D hG N _ _ pD (l h) (identify E hG hJ j hj N x)
    (identify E hG hJ j hj N (((res E hJ).obj (small j hj N)).representation h x)) ?_
  rw [encoded,encoded,realize_act,comm]

end CuspidalInduction.Passage

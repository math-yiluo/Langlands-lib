import Langlands.Representation.CuspidalInduction.AllCarriers
import Langlands.Representation.CuspidalInduction.IdentityCover

/-! The ordinary assignment uses the identical small model construction.
Only the range of an existing section over the identity is needed to pass
from downstairs vanishing to upstairs vanishing. -/
noncomputable section
namespace CuspidalInduction
open Langlands Cover
universe k u t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type t} [TopologicalSpace T] [MulAction G T]
    {D : DepthGeometry G T} {pairs : Subgroup G → Subgroup G → Prop}

def CuspidalInput (pairs : Subgroup G → Subgroup G → Prop) (A : SmoothRep κ G) :=
  A.IsIrreducible ∧ Vanishes A.representation (radicals pairs)

theorem CuspidalInput.identity {A : SmoothRep κ G} (h : CuspidalInput pairs A) :
    GenuineCuspidal pairs (1 : (MonoidHom.id G).ker →* κˣ) A := by
  refine ⟨h.1,identity_genuine _,?_⟩
  rintro _ ⟨P,U,hp,s,hs,rfl⟩
  rw [identity_range hs.1.2]
  exact h.2 U ⟨P,hp⟩

variable [IsTopologicalGroup G]
    (s : SmallChoice D pairs (1 : (MonoidHom.id G).ker →* κˣ))
    (A : SmoothRep.{k,u,w} κ G) (h : CuspidalInput pairs A)

def ordinarySelected : Set (T × Submodule κ A) := selected s A h.identity

theorem ordinarySelected_spec : Realizes A.representation D.K (ordinarySelected s A h) := by
  obtain ⟨⟨i,hi,_⟩,spec⟩ := selected_spec s A h.identity
  exact ordinary_orbit D A.representation hi (spec i hi)

theorem ordinarySelected_natural (B : SmoothRep.{k,u,z} κ G) (l : CuspidalInput pairs B)
    (e : A.representation.Equiv B.representation) :
    transport e (ordinarySelected s A h) = ordinarySelected s B l :=
  selected_natural s A h.identity B l.identity e

theorem ordinarySelected_types :
    OrbitTypes.{k,u,t,w,z} A.representation (ordinarySelected s A h) :=
  (ordinarySelected_spec s A h).types D A.isSmooth h.1 (ordinarySelected_natural s A h A h)

end CuspidalInduction
